using BepInEx;
using BepInEx.Configuration;
using HarmonyLib;
using System;
using System.Collections;
using System.Collections.Generic;
using System.Linq.Expressions;
using System.Reflection;
using UnityEngine;

namespace ActiveProtectionSystem {
    [BepInPlugin(ModTitle, ModTitleDisplayed, ModVersion)]
    public sealed class Plugin : BaseUnityPlugin {
        public const string ModTitle = "com.activeprotectionsystem";
        public const string ModTitleDisplayed = "Active Protection System";
        public const string ModVersion = "2.3.3";

        private const float ThreatPollInterval = 0.033f;
        private const float SceneFallbackInterval = 0.10f;
        private const float FireScanInterval = 0.05f;
        private const float FireWindowDuration = 0.45f;
        private const float TargetInitGrace = 0.25f;
        private const byte ClassOther = 0;
        private const byte ClassIrmS1 = 1;
        private const byte ClassIrmS2 = 2;

        private enum SessionMode {
            None,
            Singleplayer,
            Multiplayer
        }

        private sealed class WarningExtractor {
            public Func<MissileWarning, object> Getter;
            public Func<object, Missile> InnerGetter;
        }

        // Configuration
        private static ConfigEntry<KeyCode> _toggleKey;
        private static ConfigEntry<KeyCode> _secondaryToggleKey;
        private static ConfigEntry<bool> _enabledOnSpawn;
        private static ConfigEntry<float> _maxRange;
        private static ConfigEntry<bool> _ignoreGroundIrmS1;
        private static ConfigEntry<bool> _ignoreGroundIrmS2;
        private static ConfigEntry<bool> _showHudIndicator;

        // Compiled reflection accessors
        private static readonly Func<CombatHUD, List<Unit>> GetHudUnits = CompileFieldGetter<CombatHUD, List<Unit>>(
            AccessTools.Field(typeof(CombatHUD), "targetList")
            ?? AccessTools.GetDeclaredFields(typeof(CombatHUD)).Find(f => typeof(List<Unit>).IsAssignableFrom(f.FieldType)));
        private static readonly Func<CombatHUD, ICollection<PersistentID>> GetHudIds = CompileFieldGetter<CombatHUD, ICollection<PersistentID>>(
            AccessTools.GetDeclaredFields(typeof(CombatHUD)).Find(f => typeof(ICollection<PersistentID>).IsAssignableFrom(f.FieldType)));
        private static readonly Func<CombatHUD, IDictionary> GetMarkerDict = CompileFieldGetter<CombatHUD, IDictionary>(
            AccessTools.GetDeclaredFields(typeof(CombatHUD)).Find(f => typeof(IDictionary).IsAssignableFrom(f.FieldType)));

        private static readonly Type NetworkManagerType = FindTypeByShortName("NetworkManagerNuclearOption");
        private static readonly Type SteamLobbyType = FindTypeByShortName("SteamLobby");
        private static readonly MemberInfo SteamLobbyInstanceMember = FindStaticInstanceMember(SteamLobbyType);
        private static readonly FieldInfo HostedLobbyField = SteamLobbyType != null ? AccessTools.Field(SteamLobbyType, "_hostedLobby") : null;
        private static readonly FieldInfo JoinedLobbyField = SteamLobbyType != null ? AccessTools.Field(SteamLobbyType, "_joinedLobby") : null;

        private static readonly WarningExtractor[] WarningExtractors = BuildWarningExtractors();
        private static readonly Func<Missile, Unit>[] OwnerUnitGetters = CompileMissileMemberGetters<Unit>(false);
        private static readonly Func<Missile, PersistentID>[] OwnerIdGetters = CompileMissileMemberGetters<PersistentID>(false);
        private static readonly Func<Missile, Unit>[] TargetUnitGetters = CompileTargetMemberGetters<Unit>();
        private static readonly Func<Missile, PersistentID>[] TargetIdGetters = CompileTargetMemberGetters<PersistentID>();
        private static readonly Func<Missile, object>[] MetadataGetters = CompileMetadataGetters();
        private static readonly object[] TrueArg = { true };
        private static MethodInfo _markerSelectMethod;
        private static MemberInfo _socketTypeMember;
        private static bool _socketTypeResolved;

        // Runtime buffers
        private static readonly List<Unit> SavedTargets = new List<Unit>(8);
        private static readonly List<Missile> CandidateThreats = new List<Missile>(16);
        private static readonly List<Missile> OrderedActive = new List<Missile>(16);
        private static readonly List<Missile> ActiveInterceptors = new List<Missile>(8);
        private static readonly List<Missile> StaleKeys = new List<Missile>(16);
        private static readonly HashSet<Missile> KnownIncoming = new HashSet<Missile>();
        private static readonly HashSet<Missile> KnownInterceptors = new HashSet<Missile>();
        private static readonly HashSet<Missile> PlayerMissiles = new HashSet<Missile>();
        private static readonly HashSet<Missile> NonPlayerMissiles = new HashSet<Missile>();
        private static readonly Dictionary<Missile, Missile> Engaged = new Dictionary<Missile, Missile>(8);
        private static readonly Dictionary<Missile, float> InterceptorFirstSeen = new Dictionary<Missile, float>(8);
        private static readonly Dictionary<Missile, byte> IrmClassCache = new Dictionary<Missile, byte>(32);
        private static float[] _distBuffer = new float[32];

        // HUD styling & cached GUIContent
        private static readonly Color LockColor = new Color(1f, 0.78f, 0.2f);
        private static readonly Color OnColor = new Color(0.35f, 1f, 0.45f);
        private static readonly Color OffColor = new Color(0.65f, 0.65f, 0.65f);
        private static readonly Color DisabledMpColor = new Color(0.95f, 0.35f, 0.35f);
        private static readonly GUIContent HudContent = new GUIContent("APS: OFF");
        private static GUIStyle _hudStyle;
        private static Rect _hudRect;
        private static int _screenW;
        private static int _screenH;
        private static int _lastHudCount = -1;
        private static string _lockText = "APS: LOCK";
        private static string _lastHudText = "APS: OFF";

        private static SessionMode _sessionMode = SessionMode.None;
        private static CombatHUD _hud;
        private static Aircraft _aircraft;
        private static MissileWarning _warning;
        private static float _nextThreatPollTime;
        private static float _nextSceneFallbackTime;
        private static float _nextFireScanTime;
        private static float _fireWindowUntil = float.NegativeInfinity;
        private static bool _active;
        private static bool _hasSavedTargets;
        private Harmony _harmony;

        private void Awake() {
            _toggleKey = Config.Bind("Controls", "toggleKey", KeyCode.JoystickButton0, "APS toggle");
            _secondaryToggleKey = Config.Bind("Controls", "secondaryToggleKey", KeyCode.None, "(Optional) Secondary key");
            _enabledOnSpawn = Config.Bind("Behavior", "enabledOnEnteringAircraft", false, "Enables APS when you spawn");
            _maxRange = Config.Bind("Targeting", "maxAcquisitionRangeMeters", 0f, "Maximum range in meters to auto lock incoming missiles (0 = unlimited)");
            _ignoreGroundIrmS1 = Config.Bind("Targeting", "ignoreGroundIrmS1", true, "Ignore ground-launched IRM-S1 missiles");
            _ignoreGroundIrmS2 = Config.Bind("Targeting", "ignoreGroundIrmS2", true, "Ignore ground-launched IRM-S2 missiles");
            _showHudIndicator = Config.Bind("HUD", "showHudIndicator", true, "Shows APS ON/OFF/LOCK status indicator");

            enabled = _showHudIndicator.Value;
            _showHudIndicator.SettingChanged += (s, e) => enabled = _showHudIndicator.Value;

            _harmony = Harmony.CreateAndPatchAll(typeof(Plugin), ModTitle);
            PatchWeaponFire(_harmony);
            PatchSessionLifecycle(_harmony);

            Logger.LogInfo($"{ModTitleDisplayed} v{ModVersion} loaded (Singleplayer Only).");
        }

        private void OnDestroy() {
            _harmony?.UnpatchSelf();
            _sessionMode = SessionMode.None;
            ResetState(false);
        }

        private static void PatchWeaponFire(Harmony harmony) {
            HarmonyMethod fireHook = new HarmonyMethod(typeof(Plugin), nameof(OnWeaponFired));
            foreach (MethodInfo m in AccessTools.GetDeclaredMethods(typeof(WeaponManager))) {
                if (m.IsAbstract || m.IsGenericMethodDefinition || m.IsSpecialName)
                    continue;
                string name = m.Name;
                if ((name.IndexOf("Fire", StringComparison.OrdinalIgnoreCase) >= 0 ||
                     name.IndexOf("Launch", StringComparison.OrdinalIgnoreCase) >= 0) &&
                    name.IndexOf("Can", StringComparison.OrdinalIgnoreCase) < 0 &&
                    name.IndexOf("Get", StringComparison.OrdinalIgnoreCase) < 0 &&
                    name.IndexOf("Set", StringComparison.OrdinalIgnoreCase) < 0 &&
                    name.IndexOf("Check", StringComparison.OrdinalIgnoreCase) < 0) {
                    try { harmony.Patch(m, postfix: fireHook); } catch { }
                }
            }
        }

        private static void PatchSessionLifecycle(Harmony harmony) {
            if (NetworkManagerType != null) {
                MethodInfo startHost = AccessTools.Method(NetworkManagerType, "StartHostAsync");
                if (startHost != null) {
                    try { harmony.Patch(startHost, postfix: new HarmonyMethod(typeof(Plugin), nameof(OnStartHost))); } catch { }
                }
                MethodInfo stopNet = AccessTools.Method(NetworkManagerType, "Stop");
                if (stopNet != null) {
                    try { harmony.Patch(stopNet, postfix: new HarmonyMethod(typeof(Plugin), nameof(OnNetworkStop))); } catch { }
                }
            }

            if (SteamLobbyType != null) {
                MethodInfo joinLobby = AccessTools.Method(SteamLobbyType, "TryJoinLobby");
                if (joinLobby != null) {
                    try { harmony.Patch(joinLobby, postfix: new HarmonyMethod(typeof(Plugin), nameof(OnTryJoinLobby))); } catch { }
                }
            }
        }

        private void OnGUI() {
            if (Event.current.type != EventType.Repaint)
                return;

            CombatHUD hud = _hud != null ? _hud : SceneSingleton<CombatHUD>.i;
            if (hud == null || hud.aircraft == null || hud.aircraft.disabled)
                return;

            if (_hudStyle == null) {
                _hudStyle = new GUIStyle(GUI.skin.label) {
                    fontSize = 14,
                    fontStyle = FontStyle.Bold,
                    alignment = TextAnchor.MiddleRight
                };
                _hudStyle.normal.textColor = OffColor;
            }

            if (_screenW != Screen.width || _screenH != Screen.height) {
                _screenW = Screen.width;
                _screenH = Screen.height;
                _hudRect = new Rect(_screenW - 220f, _screenH - 65f, 200f, 24f);
            }

            string text;
            Color color;
            if (_sessionMode == SessionMode.Multiplayer) {
                text = "APS: MP LOCK";
                color = DisabledMpColor;
            } else {
                int count = _active ? OrderedActive.Count : 0;
                if (count > 0) {
                    if (_lastHudCount != count) {
                        _lastHudCount = count;
                        _lockText = count > 1 ? $"APS: LOCK ({count})" : "APS: LOCK";
                    }
                    text = _lockText;
                    color = LockColor;
                } else if (_active) {
                    text = "APS: ON";
                    color = OnColor;
                } else {
                    text = "APS: OFF";
                    color = OffColor;
                }
            }

            if (!ReferenceEquals(_lastHudText, text)) {
                _lastHudText = text;
                HudContent.text = text;
                _hudStyle.normal.textColor = color;
            }

            GUI.Label(_hudRect, HudContent, _hudStyle);
        }

        private static void ResetState(bool defaultActive) {
            _hud = null;
            _aircraft = null;
            _warning = null;
            _nextThreatPollTime = 0f;
            _nextSceneFallbackTime = 0f;
            _nextFireScanTime = 0f;
            _fireWindowUntil = float.NegativeInfinity;
            _active = defaultActive;
            _hasSavedTargets = false;
            SavedTargets.Clear();
            CandidateThreats.Clear();
            OrderedActive.Clear();
            ActiveInterceptors.Clear();
            KnownIncoming.Clear();
            KnownInterceptors.Clear();
            PlayerMissiles.Clear();
            NonPlayerMissiles.Clear();
            Engaged.Clear();
            InterceptorFirstSeen.Clear();
            IrmClassCache.Clear();
        }

        // --- Session Mode Handlers (Singleplayer vs. Multiplayer Lockout) ---

        private static void OnStartHost(object[] __args) {
            object options = (__args != null && __args.Length > 0) ? __args[0] : null;
            if (IsOfflineHostOptions(options)) {
                _sessionMode = SessionMode.Singleplayer;
            } else {
                _sessionMode = SessionMode.Multiplayer;
                DisableForMultiplayer();
            }
        }

        private static void OnTryJoinLobby() {
            _sessionMode = SessionMode.Multiplayer;
            DisableForMultiplayer();
        }

        private static void OnNetworkStop() {
            _sessionMode = SessionMode.None;
            ResetState(false);
        }

        private static bool IsOfflineHostOptions(object options) {
            if (options == null)
                return false;

            if (!_socketTypeResolved) {
                _socketTypeResolved = true;
                Type optType = options.GetType();
                _socketTypeMember = (MemberInfo)AccessTools.Property(optType, "SocketType")
                                    ?? AccessTools.Field(optType, "SocketType");
            }

            object socketVal = null;
            if (_socketTypeMember is PropertyInfo prop)
                socketVal = prop.GetValue(options, null);
            else if (_socketTypeMember is FieldInfo field)
                socketVal = field.GetValue(options);

            return socketVal != null && string.Equals(socketVal.ToString(), "Offline", StringComparison.OrdinalIgnoreCase);
        }

        private static void DisableForMultiplayer() {
            CombatHUD hud = _hud != null ? _hud : SceneSingleton<CombatHUD>.i;
            if (hud != null && (_hasSavedTargets || OrderedActive.Count > 0))
                RestoreSavedTargets(hud);
            ResetState(false);
        }

        private static bool IsLobbyEntryValid(object lobbyEntry) {
            if (lobbyEntry == null)
                return false;
            Type t = lobbyEntry.GetType();
            PropertyInfo prop = AccessTools.Property(t, "IsValid");
            if (prop != null && prop.PropertyType == typeof(bool))
                return (bool)prop.GetValue(lobbyEntry, null);
            FieldInfo field = AccessTools.Field(t, "IsValid");
            if (field != null && field.FieldType == typeof(bool))
                return (bool)field.GetValue(lobbyEntry);
            return false;
        }

        private static SessionMode ResolveFallbackSessionMode() {
            try {
                object lobbyInst = null;
                if (SteamLobbyInstanceMember is PropertyInfo prop)
                    lobbyInst = prop.GetValue(null, null);
                else if (SteamLobbyInstanceMember is FieldInfo field)
                    lobbyInst = field.GetValue(null);

                if (lobbyInst != null) {
                    object hosted = HostedLobbyField?.GetValue(lobbyInst);
                    if (IsLobbyEntryValid(hosted))
                        return SessionMode.Multiplayer;

                    object joined = JoinedLobbyField?.GetValue(lobbyInst);
                    if (IsLobbyEntryValid(joined))
                        return SessionMode.Multiplayer;
                }
            } catch { }

            return SessionMode.Singleplayer;
        }

        // --- HUD Target Selection ---

        private static void HighlightMarker(CombatHUD hud, Unit unit) {
            IDictionary markers = GetMarkerDict?.Invoke(hud);
            if (markers == null || !markers.Contains(unit.persistentID))
                return;

            object marker = markers[unit.persistentID];
            if (marker == null)
                return;

            if (_markerSelectMethod == null) {
                _markerSelectMethod = AccessTools.GetDeclaredMethods(marker.GetType())
                    .Find(m => m.Name.Contains("Select") && m.GetParameters().Length <= 1);
            }
            if (_markerSelectMethod != null) {
                ParameterInfo[] p = _markerSelectMethod.GetParameters();
                if (p.Length == 0)
                    _markerSelectMethod.Invoke(marker, null);
                else if (p[0].ParameterType == typeof(bool))
                    _markerSelectMethod.Invoke(marker, TrueArg);
            }
        }

        private static void AppendSecondaryHudTargets<T>(CombatHUD hud, IList<T> units, int startIndex) where T : Unit {
            List<Unit> hudUnits = GetHudUnits?.Invoke(hud);
            ICollection<PersistentID> hudIds = GetHudIds?.Invoke(hud);

            for (int i = startIndex; i < units.Count; i++) {
                T u = units[i];
                if (u == null || u.disabled)
                    continue;

                if (!hud.MarkerExists(u))
                    hud.CreateMarker(u.persistentID);

                bool added = false;
                if (hudUnits != null && !hudUnits.Contains(u)) {
                    hudUnits.Add(u);
                    added = true;
                }
                if (hudIds != null && !hudIds.Contains(u.persistentID)) {
                    hudIds.Add(u.persistentID);
                    added = true;
                }
                if (added)
                    HighlightMarker(hud, u);
            }
        }

        private static void ApplyHudSelection<T>(CombatHUD hud, IList<T> units) where T : Unit {
            hud.DeselectAll();

            int primaryIdx = -1;
            for (int i = 0; i < units.Count; i++) {
                T u = units[i];
                if (u != null && !u.disabled) {
                    primaryIdx = i;
                    break;
                }
            }

            if (primaryIdx < 0)
                return;

            T primary = units[primaryIdx];
            if (!hud.MarkerExists(primary))
                hud.CreateMarker(primary.persistentID);
            hud.SelectUnit(primary);

            if (units.Count > primaryIdx + 1)
                AppendSecondaryHudTargets(hud, units, primaryIdx + 1);
        }

        private static void CaptureSavedTargets(CombatHUD hud) {
            SavedTargets.Clear();
            List<Unit> current = GetHudUnits?.Invoke(hud);
            if (current != null) {
                foreach (Unit u in current) {
                    if (u != null && !u.disabled)
                        SavedTargets.Add(u);
                }
            }
            _hasSavedTargets = true;
        }

        private static void RestoreSavedTargets(CombatHUD hud) {
            OrderedActive.Clear();
            ActiveInterceptors.Clear();
            Engaged.Clear();
            InterceptorFirstSeen.Clear();
            _fireWindowUntil = float.NegativeInfinity;
            if (!_hasSavedTargets)
                return;

            ApplyHudSelection(hud, SavedTargets);
            SavedTargets.Clear();
            _hasSavedTargets = false;
        }

        // --- Ownership & Lazy Classification ---

        private static bool IsOwnedByPlayer(Missile m) {
            if (PlayerMissiles.Contains(m))
                return true;
            if (NonPlayerMissiles.Contains(m))
                return false;

            for (int i = 0; i < OwnerUnitGetters.Length; i++) {
                Unit owner = OwnerUnitGetters[i](m);
                if (owner != null) {
                    if (ReferenceEquals(owner, _aircraft)) {
                        PlayerMissiles.Add(m);
                        return true;
                    }
                    NonPlayerMissiles.Add(m);
                    return false;
                }
            }

            PersistentID ownId = _aircraft.persistentID;
            for (int i = 0; i < OwnerIdGetters.Length; i++) {
                PersistentID ownerId = OwnerIdGetters[i](m);
                if (!Equals(ownerId, default(PersistentID))) {
                    if (Equals(ownerId, ownId)) {
                        PlayerMissiles.Add(m);
                        return true;
                    }
                    NonPlayerMissiles.Add(m);
                    return false;
                }
            }

            return false;
        }

        private static bool ShouldIgnoreThreat(Missile m, bool ignoreS1, bool ignoreS2) {
            byte cls = ClassifyMissile(m);
            if ((cls == ClassIrmS1 && !ignoreS1) || (cls == ClassIrmS2 && !ignoreS2) || cls == ClassOther)
                return false;

            for (int i = 0; i < OwnerUnitGetters.Length; i++) {
                Unit owner = OwnerUnitGetters[i](m);
                if (owner != null && !ReferenceEquals(owner, _aircraft))
                    return !(owner is Aircraft);
            }
            return m.transform.position.y < 150f;
        }

        private static byte ClassifyMissile(Missile m) {
            if (IrmClassCache.TryGetValue(m, out byte cached))
                return cached;

            byte cls = MatchIrmClass(m.name);
            if (cls == ClassOther)
                cls = MatchIrmClass(m.GetType().Name);
            for (int i = 0; cls == ClassOther && i < MetadataGetters.Length; i++)
                cls = MatchIrmClass(MetadataGetters[i](m));

            IrmClassCache[m] = cls;
            return cls;
        }

        private static byte MatchIrmClass(object candidate) {
            if (candidate == null)
                return ClassOther;

            string text = candidate as string ?? (candidate as UnityEngine.Object)?.name ?? candidate.GetType().Name;
            if (string.IsNullOrEmpty(text))
                return ClassOther;

            if (ContainsIrmToken(text, "IRM-S1", "IRM_S1", "IRMS1", "S1"))
                return ClassIrmS1;
            if (ContainsIrmToken(text, "IRM-S2", "IRM_S2", "IRMS2", "S2"))
                return ClassIrmS2;
            return ClassOther;
        }

        private static bool ContainsIrmToken(string text, string hyphenTag, string underTag, string compactTag, string shortTag) {
            if (text.IndexOf(hyphenTag, StringComparison.OrdinalIgnoreCase) >= 0 ||
                text.IndexOf(underTag, StringComparison.OrdinalIgnoreCase) >= 0 ||
                text.IndexOf(compactTag, StringComparison.OrdinalIgnoreCase) >= 0)
                return true;

            int idx = 0;
            while ((idx = text.IndexOf(shortTag, idx, StringComparison.OrdinalIgnoreCase)) >= 0) {
                bool leftOk = idx == 0 || !char.IsLetterOrDigit(text[idx - 1]);
                int end = idx + shortTag.Length;
                bool rightOk = end >= text.Length || !char.IsDigit(text[end]);
                if (leftOk && rightOk)
                    return true;
                idx = end;
            }
            return false;
        }

        // --- Interceptor & Engagement Tracking ---

        private static void OnWeaponFired(WeaponManager __instance) {
            if (_sessionMode != SessionMode.Singleplayer || !_active || _aircraft == null || OrderedActive.Count == 0 || !ReferenceEquals(__instance, _aircraft.weaponManager))
                return;

            _fireWindowUntil = Time.time + FireWindowDuration;
            _nextFireScanTime = 0f;
        }

        private static bool IsTargetingPlayer(Missile m) {
            for (int i = 0; i < TargetUnitGetters.Length; i++) {
                if (ReferenceEquals(TargetUnitGetters[i](m), _aircraft))
                    return true;
            }
            PersistentID ownId = _aircraft.persistentID;
            for (int i = 0; i < TargetIdGetters.Length; i++) {
                if (Equals(TargetIdGetters[i](m), ownId))
                    return true;
            }
            return false;
        }

        private static bool MatchesTarget(Missile interceptor, Missile candidate) {
            for (int i = 0; i < TargetUnitGetters.Length; i++) {
                if (ReferenceEquals(TargetUnitGetters[i](interceptor), candidate))
                    return true;
            }
            PersistentID id = candidate.persistentID;
            for (int i = 0; i < TargetIdGetters.Length; i++) {
                if (Equals(TargetIdGetters[i](interceptor), id))
                    return true;
            }
            return false;
        }

        private static bool HasAnyAssignedTarget(Missile interceptor) {
            for (int i = 0; i < TargetUnitGetters.Length; i++) {
                if (TargetUnitGetters[i](interceptor) != null)
                    return true;
            }
            for (int i = 0; i < TargetIdGetters.Length; i++) {
                if (!Equals(TargetIdGetters[i](interceptor), default(PersistentID)))
                    return true;
            }
            return false;
        }

        private static bool IsOwnNewInterceptor(Missile m) {
            if (m == null || m.disabled || KnownInterceptors.Contains(m) || KnownIncoming.Contains(m) || IsTargetingPlayer(m))
                return false;

            if (IsOwnedByPlayer(m))
                return true;

            Vector3 delta = m.transform.position - _aircraft.transform.position;
            return delta.sqrMagnitude <= 3600f && Vector3.Dot(m.transform.forward, _aircraft.transform.forward) > 0.65f;
        }

        private static bool TryBindInterceptorToActiveThreat(Missile interceptor, out bool selectionChanged) {
            selectionChanged = false;
            for (int i = 0; i < OrderedActive.Count; i++) {
                Missile activeThreat = OrderedActive[i];
                if (MatchesTarget(interceptor, activeThreat)) {
                    KnownInterceptors.Add(interceptor);
                    InterceptorFirstSeen.Remove(interceptor);
                    ActiveInterceptors.Remove(interceptor);
                    Engaged[activeThreat] = interceptor;
                    OrderedActive.RemoveAt(i);
                    selectionChanged = true;
                    return true;
                }
            }
            return false;
        }

        private static void EvaluateNewInterceptor(Missile interceptor, float now, out bool selectionChanged) {
            selectionChanged = false;

            if (TryBindInterceptorToActiveThreat(interceptor, out selectionChanged))
                return;

            foreach (Missile alreadyEngaged in Engaged.Keys) {
                if (alreadyEngaged != null && !alreadyEngaged.disabled && MatchesTarget(interceptor, alreadyEngaged)) {
                    KnownInterceptors.Add(interceptor);
                    InterceptorFirstSeen.Remove(interceptor);
                    return;
                }
            }

            if (!InterceptorFirstSeen.TryGetValue(interceptor, out float firstSeen)) {
                firstSeen = now;
                InterceptorFirstSeen[interceptor] = firstSeen;
            }

            if ((now - firstSeen) < TargetInitGrace)
                return;

            KnownInterceptors.Add(interceptor);
            InterceptorFirstSeen.Remove(interceptor);
            if (!ActiveInterceptors.Contains(interceptor))
                ActiveInterceptors.Add(interceptor);
        }

        private static void UpdateEngagements(CombatHUD hud, float now) {
            bool inFireWindow = now <= _fireWindowUntil;
            if (Engaged.Count == 0 && InterceptorFirstSeen.Count == 0 && ActiveInterceptors.Count == 0 && !inFireWindow)
                return;

            if (Engaged.Count > 0) {
                StaleKeys.Clear();
                foreach (KeyValuePair<Missile, Missile> kv in Engaged) {
                    Missile threat = kv.Key;
                    Missile interceptor = kv.Value;
                    if (threat == null || threat.disabled || interceptor == null || interceptor.disabled ||
                        (HasAnyAssignedTarget(interceptor) && !MatchesTarget(interceptor, threat))) {
                        StaleKeys.Add(threat);
                    }
                }
                for (int i = 0; i < StaleKeys.Count; i++)
                    Engaged.Remove(StaleKeys[i]);
            }

            if (InterceptorFirstSeen.Count > 0) {
                StaleKeys.Clear();
                foreach (Missile m in InterceptorFirstSeen.Keys) {
                    if (m == null || m.disabled || KnownInterceptors.Contains(m))
                        StaleKeys.Add(m);
                }
                for (int i = 0; i < StaleKeys.Count; i++)
                    InterceptorFirstSeen.Remove(StaleKeys[i]);
            }

            bool anySelectionChanged = false;

            for (int i = ActiveInterceptors.Count - 1; i >= 0; i--) {
                Missile m = ActiveInterceptors[i];
                if (m == null || m.disabled) {
                    ActiveInterceptors.RemoveAt(i);
                    continue;
                }
                if (OrderedActive.Count > 0 && TryBindInterceptorToActiveThreat(m, out bool changed) && changed)
                    anySelectionChanged = true;
            }

            if (InterceptorFirstSeen.Count > 0) {
                StaleKeys.Clear();
                foreach (Missile pending in InterceptorFirstSeen.Keys)
                    StaleKeys.Add(pending);
                for (int i = 0; i < StaleKeys.Count; i++) {
                    EvaluateNewInterceptor(StaleKeys[i], now, out bool changed);
                    if (changed)
                        anySelectionChanged = true;
                }
            }

            if (inFireWindow && OrderedActive.Count > 0 && now >= _nextFireScanTime) {
                _nextFireScanTime = now + FireScanInterval;
                Missile[] allMissiles = UnityEngine.Object.FindObjectsOfType<Missile>();
                for (int i = 0; i < allMissiles.Length; i++) {
                    Missile m = allMissiles[i];
                    if (!IsOwnNewInterceptor(m))
                        continue;

                    EvaluateNewInterceptor(m, now, out bool changed);
                    if (changed)
                        anySelectionChanged = true;
                }
            }

            if (anySelectionChanged)
                ApplyHudSelection(hud, OrderedActive);
        }

        // --- Threat Collection ---

        private static void RegisterIncoming(Missile m) {
            if (m == null || m.disabled || KnownInterceptors.Contains(m) || IsOwnedByPlayer(m))
                return;
            KnownIncoming.Add(m);
        }

        private static void CollectThreats(float now, out bool hasActiveIncoming) {
            CandidateThreats.Clear();
            hasActiveIncoming = false;

            if (_warning != null) {
                for (int i = 0; i < WarningExtractors.Length; i++) {
                    WarningExtractor ex = WarningExtractors[i];
                    object raw = ex.Getter?.Invoke(_warning);
                    if (raw == null)
                        continue;

                    if (raw is IList<Missile> mList) {
                        for (int j = 0; j < mList.Count; j++)
                            RegisterIncoming(mList[j]);
                    } else if (raw is IList objList) {
                        for (int j = 0; j < objList.Count; j++) {
                            object item = objList[j];
                            if (item is Missile direct)
                                RegisterIncoming(direct);
                            else if (item != null && ex.InnerGetter != null)
                                RegisterIncoming(ex.InnerGetter(item));
                        }
                    } else if (raw is IDictionary dict) {
                        foreach (DictionaryEntry entry in dict) {
                            RegisterIncoming(entry.Key as Missile);
                            RegisterIncoming(entry.Value as Missile);
                        }
                    } else if (raw is IEnumerable seq) {
                        foreach (object item in seq) {
                            if (item is Missile direct)
                                RegisterIncoming(direct);
                            else if (item != null && ex.InnerGetter != null)
                                RegisterIncoming(ex.InnerGetter(item));
                        }
                    }
                }

                if (_warning.TryGetNearestIncoming(out Missile nearest))
                    RegisterIncoming(nearest);
            }

            if (_warning == null || now >= _nextSceneFallbackTime) {
                _nextSceneFallbackTime = now + SceneFallbackInterval;
                Missile[] sceneMissiles = UnityEngine.Object.FindObjectsOfType<Missile>();
                for (int i = 0; i < sceneMissiles.Length; i++) {
                    Missile m = sceneMissiles[i];
                    if (m != null && !m.disabled && !KnownIncoming.Contains(m) && !KnownInterceptors.Contains(m) && IsTargetingPlayer(m))
                        RegisterIncoming(m);
                }
            }

            if (KnownIncoming.Count == 0) {
                PruneCaches();
                return;
            }

            StaleKeys.Clear();
            foreach (Missile m in KnownIncoming) {
                if (m == null || m.disabled || KnownInterceptors.Contains(m))
                    StaleKeys.Add(m);
            }
            for (int i = 0; i < StaleKeys.Count; i++)
                KnownIncoming.Remove(StaleKeys[i]);

            PruneCaches();

            Vector3 pos = _aircraft.transform.position;
            float max = _maxRange.Value;
            float maxSqr = max > 0f ? max * max : float.PositiveInfinity;
            bool ignoreS1 = _ignoreGroundIrmS1.Value;
            bool ignoreS2 = _ignoreGroundIrmS2.Value;
            bool checkIgnore = ignoreS1 || ignoreS2;

            foreach (Missile m in KnownIncoming) {
                if (IsOwnedByPlayer(m))
                    continue;
                if (checkIgnore && ShouldIgnoreThreat(m, ignoreS1, ignoreS2))
                    continue;

                hasActiveIncoming = true;
                if (Engaged.ContainsKey(m))
                    continue;

                float distSqr = (m.transform.position - pos).sqrMagnitude;
                if (distSqr > maxSqr)
                    continue;

                int idx = CandidateThreats.Count;
                if (idx == _distBuffer.Length)
                    Array.Resize(ref _distBuffer, _distBuffer.Length * 2);
                _distBuffer[idx] = distSqr;
                CandidateThreats.Add(m);
            }

            // Insertion sort closest-first
            for (int i = 1; i < CandidateThreats.Count; i++) {
                Missile key = CandidateThreats[i];
                float keyDist = _distBuffer[i];
                int j = i - 1;
                while (j >= 0 && _distBuffer[j] > keyDist) {
                    CandidateThreats[j + 1] = CandidateThreats[j];
                    _distBuffer[j + 1] = _distBuffer[j];
                    j--;
                }
                CandidateThreats[j + 1] = key;
                _distBuffer[j + 1] = keyDist;
            }
        }

        private static void PruneCaches() {
            if (PlayerMissiles.Count > 0) {
                StaleKeys.Clear();
                foreach (Missile m in PlayerMissiles) {
                    if (m == null || m.disabled)
                        StaleKeys.Add(m);
                }
                for (int i = 0; i < StaleKeys.Count; i++)
                    PlayerMissiles.Remove(StaleKeys[i]);
            }

            if (NonPlayerMissiles.Count > 0) {
                StaleKeys.Clear();
                foreach (Missile m in NonPlayerMissiles) {
                    if (m == null || m.disabled)
                        StaleKeys.Add(m);
                }
                for (int i = 0; i < StaleKeys.Count; i++)
                    NonPlayerMissiles.Remove(StaleKeys[i]);
            }

            if (IrmClassCache.Count > 0) {
                StaleKeys.Clear();
                foreach (Missile m in IrmClassCache.Keys) {
                    if (m == null || m.disabled)
                        StaleKeys.Add(m);
                }
                for (int i = 0; i < StaleKeys.Count; i++)
                    IrmClassCache.Remove(StaleKeys[i]);
            }
        }

        // --- Main Control Loop ---

        [HarmonyPatch(typeof(PilotPlayerState), "PlayerControls"), HarmonyPostfix]
        private static void OnPlayerControls() {
            CombatHUD hud = SceneSingleton<CombatHUD>.i;
            if (hud == null || hud.aircraft == null || hud.aircraft.disabled || hud.aircraft.weaponManager == null) {
                ResetState(false);
                return;
            }

            _hud = hud;
            if (_sessionMode == SessionMode.None)
                _sessionMode = ResolveFallbackSessionMode();

            if (_sessionMode == SessionMode.Multiplayer) {
                if (_active || _hasSavedTargets || OrderedActive.Count > 0)
                    DisableForMultiplayer();
                return;
            }

            if (!ReferenceEquals(_aircraft, hud.aircraft)) {
                ResetState(_enabledOnSpawn.Value);
                _hud = hud;
                _aircraft = hud.aircraft;
                _warning = _aircraft.GetComponent<MissileWarning>();
            }

            if (Time.timeScale > 0f &&
                ((_toggleKey.Value != KeyCode.None && Input.GetKeyDown(_toggleKey.Value)) ||
                 (_secondaryToggleKey.Value != KeyCode.None && Input.GetKeyDown(_secondaryToggleKey.Value)))) {
                _active = !_active;
                if (!_active) {
                    RestoreSavedTargets(hud);
                    return;
                }
                _nextThreatPollTime = 0f;
                _nextSceneFallbackTime = 0f;
            }

            if (!_active)
                return;

            float now = Time.time;
            UpdateEngagements(hud, now);

            if (now < _nextThreatPollTime)
                return;
            _nextThreatPollTime = now + ThreatPollInterval;

            CollectThreats(now, out bool hasActiveIncoming);
            if (CandidateThreats.Count == 0) {
                if (_hasSavedTargets && !hasActiveIncoming && Engaged.Count == 0)
                    RestoreSavedTargets(hud);
                return;
            }

            if (!_hasSavedTargets) {
                CaptureSavedTargets(hud);
                OrderedActive.Clear();
            }

            bool changed = false;
            for (int i = OrderedActive.Count - 1; i >= 0; i--) {
                Missile existing = OrderedActive[i];
                if (existing == null || existing.disabled || !CandidateThreats.Contains(existing)) {
                    OrderedActive.RemoveAt(i);
                    changed = true;
                }
            }

            for (int i = 0; i < CandidateThreats.Count; i++) {
                Missile m = CandidateThreats[i];
                if (!OrderedActive.Contains(m)) {
                    OrderedActive.Add(m);
                    changed = true;
                }
            }

            List<Unit> hudUnits = GetHudUnits?.Invoke(hud);
            if (changed || (hudUnits != null && OrderedActive.Count > 0 && !hudUnits.Contains(OrderedActive[0]))) {
                ApplyHudSelection(hud, OrderedActive);
            } else if (OrderedActive.Count > 1) {
                AppendSecondaryHudTargets(hud, OrderedActive, 1);
            }
        }

        // --- Reflection Helpers ---

        private static Type FindTypeByShortName(string shortName) {
            Type direct = AccessTools.TypeByName(shortName);
            if (direct != null)
                return direct;

            Assembly[] assemblies = AppDomain.CurrentDomain.GetAssemblies();
            for (int i = 0; i < assemblies.Length; i++) {
                try {
                    Type[] types = assemblies[i].GetTypes();
                    for (int j = 0; j < types.Length; j++) {
                        if (types[j].Name == shortName)
                            return types[j];
                    }
                } catch { }
            }
            return null;
        }

        private static MemberInfo FindStaticInstanceMember(Type type) {
            if (type == null)
                return null;
            const BindingFlags flags = BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
            string[] names = { "instance", "Instance", "i", "singleton" };
            for (int i = 0; i < names.Length; i++) {
                PropertyInfo p = type.GetProperty(names[i], flags);
                if (p != null && p.CanRead && !p.PropertyType.IsValueType)
                    return p;
                FieldInfo f = type.GetField(names[i], flags);
                if (f != null && !f.FieldType.IsValueType)
                    return f;
            }
            return null;
        }

        private static Func<TOwner, TResult> CompileFieldGetter<TOwner, TResult>(FieldInfo field) {
            if (field == null)
                return null;
            ParameterExpression obj = Expression.Parameter(typeof(TOwner), "obj");
            Expression access = Expression.Field(obj, field);
            if (field.FieldType != typeof(TResult))
                access = Expression.Convert(access, typeof(TResult));
            return Expression.Lambda<Func<TOwner, TResult>>(access, obj).Compile();
        }

        private static Func<TOwner, TResult> CompileMemberGetter<TOwner, TResult>(MemberInfo member) {
            if (member is FieldInfo field)
                return CompileFieldGetter<TOwner, TResult>(field);
            if (member is PropertyInfo prop && prop.CanRead && prop.GetIndexParameters().Length == 0) {
                ParameterExpression obj = Expression.Parameter(typeof(TOwner), "obj");
                Expression access = Expression.Property(obj, prop);
                if (prop.PropertyType != typeof(TResult))
                    access = Expression.Convert(access, typeof(TResult));
                return Expression.Lambda<Func<TOwner, TResult>>(access, obj).Compile();
            }
            return null;
        }

        private static bool IsTargetMemberName(string name) {
            return name.IndexOf("target", StringComparison.OrdinalIgnoreCase) >= 0 ||
                   name.IndexOf("lock", StringComparison.OrdinalIgnoreCase) >= 0 ||
                   name.IndexOf("victim", StringComparison.OrdinalIgnoreCase) >= 0 ||
                   name.IndexOf("designated", StringComparison.OrdinalIgnoreCase) >= 0 ||
                   name.IndexOf("track", StringComparison.OrdinalIgnoreCase) >= 0 ||
                   name.IndexOf("homing", StringComparison.OrdinalIgnoreCase) >= 0;
        }

        private static Func<Missile, TResult>[] CompileMissileMemberGetters<TResult>(bool wantTarget) {
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
            List<Func<Missile, TResult>> list = new List<Func<Missile, TResult>>();
            for (Type t = typeof(Missile); t != null && t != typeof(MonoBehaviour); t = t.BaseType) {
                foreach (FieldInfo f in t.GetFields(flags)) {
                    if (typeof(TResult).IsAssignableFrom(f.FieldType) && IsTargetMemberName(f.Name) == wantTarget) {
                        Func<Missile, TResult> getter = CompileFieldGetter<Missile, TResult>(f);
                        if (getter != null)
                            list.Add(getter);
                    }
                }
                foreach (PropertyInfo p in t.GetProperties(flags)) {
                    if (typeof(TResult).IsAssignableFrom(p.PropertyType) && IsTargetMemberName(p.Name) == wantTarget) {
                        Func<Missile, TResult> getter = CompileMemberGetter<Missile, TResult>(p);
                        if (getter != null)
                            list.Add(getter);
                    }
                }
            }
            return list.ToArray();
        }

        private static Func<Missile, TResult>[] CompileTargetMemberGetters<TResult>() {
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
            List<Func<Missile, TResult>> list = new List<Func<Missile, TResult>>(CompileMissileMemberGetters<TResult>(true));

            for (Type t = typeof(Missile); t != null && t != typeof(MonoBehaviour); t = t.BaseType) {
                foreach (MemberInfo member in t.GetMembers(flags)) {
                    Type subType = member is FieldInfo f ? f.FieldType : (member is PropertyInfo p && p.CanRead && p.GetIndexParameters().Length == 0 ? p.PropertyType : null);
                    if (subType == null || subType.IsPrimitive || subType == typeof(string) || typeof(UnityEngine.Object).IsAssignableFrom(subType))
                        continue;

                    string mName = member.Name;
                    if (mName.IndexOf("seeker", StringComparison.OrdinalIgnoreCase) < 0 &&
                        mName.IndexOf("guidance", StringComparison.OrdinalIgnoreCase) < 0 &&
                        mName.IndexOf("sensor", StringComparison.OrdinalIgnoreCase) < 0 &&
                        mName.IndexOf("homing", StringComparison.OrdinalIgnoreCase) < 0 &&
                        mName.IndexOf("tracker", StringComparison.OrdinalIgnoreCase) < 0)
                        continue;

                    ParameterExpression root = Expression.Parameter(typeof(Missile), "m");
                    Expression subAccess = member is FieldInfo sf ? (Expression)Expression.Field(root, sf) : Expression.Property(root, (PropertyInfo)member);

                    for (Type st = subType; st != null && st != typeof(object); st = st.BaseType) {
                        foreach (MemberInfo inner in st.GetMembers(flags)) {
                            Type leafType = inner is FieldInfo lf ? lf.FieldType : (inner is PropertyInfo lp && lp.CanRead && lp.GetIndexParameters().Length == 0 ? lp.PropertyType : null);
                            if (leafType == null || !typeof(TResult).IsAssignableFrom(leafType) || !IsTargetMemberName(inner.Name))
                                continue;

                            Expression leafAccess = inner is FieldInfo lfi ? (Expression)Expression.Field(subAccess, lfi) : Expression.Property(subAccess, (PropertyInfo)inner);
                            if (leafType != typeof(TResult))
                                leafAccess = Expression.Convert(leafAccess, typeof(TResult));

                            Expression body = subType.IsValueType
                                ? leafAccess
                                : Expression.Condition(Expression.Equal(subAccess, Expression.Constant(null, subType)), Expression.Default(typeof(TResult)), leafAccess);
                            list.Add(Expression.Lambda<Func<Missile, TResult>>(body, root).Compile());
                        }
                    }
                }
            }
            return list.ToArray();
        }

        private static Func<Missile, object>[] CompileMetadataGetters() {
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
            List<Func<Missile, object>> list = new List<Func<Missile, object>>();
            for (Type t = typeof(Missile); t != null && t != typeof(MonoBehaviour); t = t.BaseType) {
                foreach (FieldInfo f in t.GetFields(flags)) {
                    if (f.FieldType == typeof(string) ||
                        f.Name.IndexOf("weapon", StringComparison.OrdinalIgnoreCase) >= 0 ||
                        f.Name.IndexOf("munition", StringComparison.OrdinalIgnoreCase) >= 0 ||
                        f.Name.IndexOf("info", StringComparison.OrdinalIgnoreCase) >= 0 ||
                        f.Name.IndexOf("type", StringComparison.OrdinalIgnoreCase) >= 0 ||
                        f.Name.IndexOf("name", StringComparison.OrdinalIgnoreCase) >= 0) {
                        list.Add(CompileFieldGetter<Missile, object>(f));
                    }
                }
            }
            return list.ToArray();
        }

        private static WarningExtractor[] BuildWarningExtractors() {
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
            List<WarningExtractor> list = new List<WarningExtractor>();

            for (Type t = typeof(MissileWarning); t != null && t != typeof(MonoBehaviour); t = t.BaseType) {
                foreach (FieldInfo f in t.GetFields(flags)) {
                    if (typeof(IEnumerable<Missile>).IsAssignableFrom(f.FieldType) || typeof(IDictionary).IsAssignableFrom(f.FieldType)) {
                        list.Add(new WarningExtractor { Getter = CompileFieldGetter<MissileWarning, object>(f) });
                        continue;
                    }
                    if (typeof(IEnumerable).IsAssignableFrom(f.FieldType) && f.FieldType.IsGenericType) {
                        Type elemType = f.FieldType.GetGenericArguments()[0];
                        FieldInfo innerField = Array.Find(elemType.GetFields(AccessTools.all), x => typeof(Missile).IsAssignableFrom(x.FieldType));
                        PropertyInfo innerProp = innerField == null
                            ? Array.Find(elemType.GetProperties(AccessTools.all), x => typeof(Missile).IsAssignableFrom(x.PropertyType) && x.GetIndexParameters().Length == 0)
                            : null;
                        if (innerField != null || innerProp != null) {
                            ParameterExpression obj = Expression.Parameter(typeof(object), "item");
                            Expression cast = Expression.Convert(obj, elemType);
                            Expression memberAccess = innerField != null
                                ? (Expression)Expression.Field(cast, innerField)
                                : Expression.Property(cast, innerProp);
                            list.Add(new WarningExtractor {
                                Getter = CompileFieldGetter<MissileWarning, object>(f),
                                InnerGetter = Expression.Lambda<Func<object, Missile>>(memberAccess, obj).Compile()
                            });
                        }
                    }
                }
            }

            return list.ToArray();
        }
    }
}