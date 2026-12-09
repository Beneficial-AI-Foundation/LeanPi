----------------------------- MODULE ConfigLock -----------------------------
(***************************************************************************)
(* The settings.json and trust.json lock model, written by hand for TLC  *)
(* from SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean. Each Veil action is one    *)
(* TLA+ action on                                                       *)
(* one record variable `s`, whose fields are the Veil state's fields, so   *)
(* the two checkers count the same states. LeanPi's lock client is         *)
(* `lockStep` with `LockConfig.config`, written as `stepView`              *)
(* (SRC/LEAN/PROOF/LeanPiProofs/Code/LockTheorems.lean) for the events the model sends. *)
(*                                                                         *)
(* scripts/tlc-check.sh runs TLC once for each `#model_check` run of       *)
(* ConfigLock.lean and ConfigLockTen.lean and compares the verdict, the    *)
(* violated properties and, for a run with no violation, the number of     *)
(* distinct states (FV-DECISIONS.md, D40).                                 *)
(***************************************************************************)
EXTENDS Naturals, TLC

CONSTANTS
  TrustFile, StartExists, PiLockFirst, MaxPause, Attempts,
  \* The only `LockVariant` switch that a client that never renews can see.
  IgnoreHeldLock,
  CheckData, CheckLock, Canary

VARIABLE s

Procs == {"lean", "pi"}

\* `Option Bool`: the model only stores `none` and `some false`.
NoneV == "none"
SomeF == "some false"

Min(a, b) == IF a < b THEN a ELSE b

(***************************************************************************)
(* LeanPi's lock client: `stepView .config` with `maxAttempts = some       *)
(* Attempts`, 10 s stale, no renew. A step returns the client's new view   *)
(* and its effect.                                                         *)
(***************************************************************************)
LockInit == [phase |-> "idle", toCommit |-> FALSE, attempts |-> 0]

Held(ph) == ph \in {"record", "startClock", "verify", "sample", "touch", "recordTouch",
                    "action", "commit"}

To(k, ph, e) == [v |-> [k EXCEPT !.phase = ph], e |-> e]
Stay(k) == [v |-> k, e |-> "none"]

Retry(k, afterRemoval) ==
  IF k.attempts + 1 >= Attempts
    THEN [v |-> [k EXCEPT !.phase = "failed", !.attempts = k.attempts + 1], e |-> "gaveUp"]
  ELSE IF afterRemoval
    THEN [v |-> [k EXCEPT !.phase = "mkdir", !.attempts = k.attempts + 1], e |-> "mkdir"]
  ELSE [v |-> [k EXCEPT !.phase = "wait", !.attempts = k.attempts + 1], e |-> "wait"]

KBegin(k) == IF k.phase = "idle" THEN To(k, "mkdir", "mkdir") ELSE Stay(k)

KMkdir(k, created) ==
  IF k.phase = "mkdir"
    THEN IF created \/ IgnoreHeldLock THEN To(k, "record", "record") ELSE To(k, "stat", "stat")
  ELSE Stay(k)

KStat(k, present, ageMs) ==
  IF k.phase = "stat"
    THEN IF present /\ ageMs > 10000 THEN To(k, "stat2", "stat2") ELSE Retry(k, FALSE)
  ELSE Stay(k)

KStat2(k, same) ==
  IF k.phase = "stat2"
    THEN IF same THEN To(k, "removeStale", "removeStale") ELSE Retry(k, FALSE)
  ELSE Stay(k)

KRemoved(k) == IF k.phase = "removeStale" THEN Retry(k, TRUE) ELSE Stay(k)

KWaited(k, expired) ==
  IF k.phase = "wait"
    THEN IF expired THEN To(k, "failed", "gaveUp") ELSE To(k, "mkdir", "mkdir")
  ELSE Stay(k)

\* `LockConfig.config` does not renew: the action runs at once, and commits at once.
KRecorded(k) == IF k.phase = "record" THEN To(k, "action", "runAction") ELSE Stay(k)

KCommitRequested(k) == IF k.phase = "action" THEN To(k, "commit", "commit") ELSE Stay(k)

KFinish(k) ==
  IF k.phase = "releaseStat" THEN [v |-> k, e |-> "releaseStat"]
  ELSE IF Held(k.phase)
    THEN [v |-> [k EXCEPT !.phase = "releaseStat", !.toCommit = FALSE], e |-> "releaseStat"]
  ELSE Stay(k)

KReleaseResult(k, owned) ==
  IF k.phase = "releaseStat"
    THEN IF owned THEN To(k, "releaseRemove", "releaseRemove") ELSE To(k, "done", "done")
  ELSE Stay(k)

KReleaseRemoved(k) == IF k.phase = "releaseRemove" THEN To(k, "done", "done") ELSE Stay(k)

(***************************************************************************)
(* The state.                                                              *)
(***************************************************************************)
Init ==
  s = [pc |-> [p \in Procs |-> "Idle"],
       lk |-> LockInit,
       piTries |-> 0,
       lockOn |-> FALSE,
       lockAge |-> 0,
       gen |-> 0,
       lockGen |-> 0,
       myGen |-> [p \in Procs |-> 0],
       obs |-> [p \in Procs |-> FALSE],
       leanRec |-> FALSE,
       fileExists |-> StartExists,
       fileInit |-> IF StartExists THEN SomeF ELSE NoneV,
       fileLean |-> NoneV,
       hasPi |-> FALSE,
       snapInit |-> [p \in Procs |-> NoneV],
       snapLean |-> [p \in Procs |-> NoneV],
       snapPi |-> [p \in Procs |-> FALSE],
       read |-> [p \in Procs |-> FALSE],
       stalled |-> FALSE,
       staller |-> "lean",
       stallUsed |-> 0,
       committed |-> [p \in Procs |-> FALSE],
       dataLost |-> FALSE,
       leanNotOwned |-> FALSE,
       leanReleasedOther |-> FALSE,
       tookOver |-> FALSE,
       piOverwrote |-> FALSE]

Instant(t, p) == t.pc[p] \notin {"Idle", "Done", "Failed"}

AllFalse == [q \in Procs |-> FALSE]

CreateLock(t, p) ==
  [t EXCEPT !.gen = t.gen + 1, !.lockOn = TRUE, !.lockGen = t.gen + 1, !.lockAge = 0,
            !.myGen[p] = t.gen + 1, !.obs = AllFalse, !.leanRec = FALSE]

RemoveLock(t) == [t EXCEPT !.lockOn = FALSE, !.lockAge = 0, !.obs = AllFalse, !.leanRec = FALSE]

Snapshot(t, p) ==
  [t EXCEPT !.snapInit[p] = t.fileInit, !.snapLean[p] = t.fileLean, !.snapPi[p] = t.hasPi,
            !.read[p] = TRUE]

\* Write the snapshot plus the writer's own entry, in place.
Commit(t, p) ==
  LET initLost == t.fileInit # NoneV /\ t.snapInit[p] # t.fileInit
      piLost == p = "lean" /\ t.hasPi /\ ~t.snapPi[p]
      notOwned == p = "lean" /\ ~(t.lockOn /\ t.lockGen = t.myGen[p])
      overwrote == p # "lean" /\ t.fileLean # NoneV /\ t.snapLean[p] # t.fileLean
  IN [t EXCEPT !.dataLost = t.dataLost \/ initLost \/ piLost \/ overwrote,
               !.leanNotOwned = t.leanNotOwned \/ notOwned,
               !.piOverwrote = t.piOverwrote \/ overwrote,
               !.fileExists = TRUE,
               !.fileInit = t.snapInit[p],
               !.fileLean = IF p = "lean" THEN SomeF ELSE t.snapLean[p],
               !.hasPi = t.snapPi[p] \/ p = "pi",
               !.committed[p] = TRUE]

Advance(t) == [t EXCEPT !.lockAge = IF t.lockOn THEN Min(t.lockAge + 1, 11) ELSE 0]

SetPc(t, p, x) == [t EXCEPT !.pc[p] = x]

(***************************************************************************)
(* The actions, in the order of ConfigLock.lean.                           *)
(***************************************************************************)
Tick ==
  /\ \A p \in Procs : ~Instant(s, p)
  /\ s' = Advance(s)

StallTick(p) ==
  /\ Instant(s, p)
  /\ \A q \in Procs : q # p => ~Instant(s, q)
  /\ ~s.stalled \/ s.staller = p
  /\ s.stallUsed < MaxPause
  /\ s' = Advance([s EXCEPT !.stalled = TRUE, !.staller = p, !.stallUsed = s.stallUsed + 1])

Start(p) ==
  /\ s.pc[p] = "Idle"
  /\ s' = IF p = "lean"
            THEN LET r == KBegin(s.lk)
                     t == [s EXCEPT !.lk = r.v]
                 IN IF r.e = "mkdir" THEN SetPc(t, p, "Want") ELSE t
          ELSE SetPc(s, p, "Check")

CheckFile(p) ==
  /\ s.pc[p] = "Check"
  /\ s' = SetPc(s, p, IF TrustFile \/ PiLockFirst \/ s.fileExists THEN "Want" ELSE "Compute")

ComputeAbsent(p) ==
  /\ s.pc[p] = "Compute"
  /\ s' = [s EXCEPT !.snapInit[p] = NoneV, !.snapLean[p] = NoneV, !.snapPi[p] = FALSE,
                    !.read[p] = TRUE, !.pc[p] = "Want"]

Mkdir(p) ==
  /\ s.pc[p] \in {"Want", "Mkdir0"}
  /\ s' = IF p = "lean"
            THEN LET r == KMkdir(s.lk, ~s.lockOn)
                     t1 == [s EXCEPT !.lk = r.v]
                     t2 == IF ~s.lockOn THEN CreateLock(t1, p) ELSE t1
                 IN SetPc(t2, p, IF r.e = "record" THEN "Record" ELSE "Stat1")
          ELSE IF s.lockOn
            THEN IF s.pc[p] = "Mkdir0"
                   THEN [s EXCEPT !.piTries = s.piTries + 1,
                                  !.pc[p] = IF s.piTries + 1 >= Attempts THEN "Failed" ELSE "Want"]
                 ELSE SetPc(s, p, "Stat1")
          ELSE SetPc(CreateLock(s, p), p, "Probe")

Stat1(p) ==
  /\ s.pc[p] = "Stat1"
  /\ s' = LET t == IF s.lockOn THEN [s EXCEPT !.obs[p] = TRUE] ELSE s
          IN IF p = "lean"
               THEN LET r1 == KStat(t.lk, t.lockOn, t.lockAge * 1000)
                        r2 == IF r1.e = "wait" THEN KWaited(r1.v, FALSE) ELSE r1
                    IN SetPc([t EXCEPT !.lk = r2.v], p,
                             IF r2.e = "stat2" THEN "Stat2"
                             ELSE IF r2.e = "gaveUp" THEN "Failed" ELSE "Want")
             ELSE IF t.lockOn
               THEN IF t.lockAge > 10
                      THEN SetPc(t, p, "RmStale")
                    ELSE [t EXCEPT !.piTries = t.piTries + 1,
                                   !.pc[p] = IF t.piTries + 1 >= Attempts THEN "Failed" ELSE "Want"]
             ELSE SetPc(t, p, "Mkdir0")

Stat2(p) ==
  /\ s.pc[p] = "Stat2"
  /\ s' = LET r1 == KStat2(s.lk, s.lockOn /\ s.obs[p])
              r2 == IF r1.e = "wait" THEN KWaited(r1.v, FALSE) ELSE r1
          IN SetPc([s EXCEPT !.lk = r2.v], p,
                   IF r2.e = "removeStale" THEN "RmStale"
                   ELSE IF r2.e = "gaveUp" THEN "Failed" ELSE "Want")

RmStale(p) ==
  /\ s.pc[p] = "RmStale"
  /\ s' = LET t == IF s.lockOn THEN RemoveLock([s EXCEPT !.tookOver = TRUE]) ELSE s
          IN IF p = "lean"
               THEN LET r == KRemoved(t.lk)
                    IN SetPc([t EXCEPT !.lk = r.v], p, IF r.e = "mkdir" THEN "Want" ELSE "Failed")
             ELSE SetPc(t, p, "Mkdir0")

ProbeWrite(p) ==
  /\ s.pc[p] = "Probe"
  /\ s' = IF s.lockOn
            THEN [s EXCEPT !.lockAge = 0, !.obs = AllFalse, !.leanRec = FALSE, !.pc[p] = "ProbeStat"]
          ELSE SetPc(s, p, "Failed")

ProbeStat(p) ==
  /\ s.pc[p] = "ProbeStat"
  /\ s' = IF s.lockOn THEN SetPc(s, p, IF s.read[p] THEN "Write" ELSE "Read")
          ELSE SetPc(s, p, "Failed")

Record(p) ==
  /\ s.pc[p] = "Record"
  /\ s' = LET t == [s EXCEPT !.leanRec = s.lockOn]
              r == KRecorded(t.lk)
          IN SetPc([t EXCEPT !.lk = r.v], p, IF r.e = "runAction" THEN "Read" ELSE "RelStat")

Read(p) ==
  /\ s.pc[p] = "Read"
  /\ s' = SetPc(Snapshot(s, p), p, "Write")

Write(p) ==
  /\ s.pc[p] = "Write"
  /\ s' = IF p = "lean"
            THEN LET gate == KCommitRequested(s.lk)
                     t1 == [s EXCEPT !.lk = gate.v]
                     t2 == IF gate.e = "commit" THEN Commit(t1, p) ELSE t1
                     r == KFinish(t2.lk)
                     t3 == [t2 EXCEPT !.lk = r.v]
                 IN IF r.e = "releaseStat" THEN SetPc(t3, p, "RelStat") ELSE t3
          ELSE SetPc(Commit(s, p), p, "Release")

Release(p) ==
  /\ s.pc[p] = "Release"
  /\ s' = SetPc(IF s.lockOn THEN RemoveLock(s) ELSE s, p, "Done")

RelStat(p) ==
  /\ s.pc[p] = "RelStat"
  /\ s' = LET r == KReleaseResult(s.lk, s.lockOn /\ s.leanRec)
          IN SetPc([s EXCEPT !.lk = r.v], p, IF r.e = "releaseRemove" THEN "RelRm" ELSE "Done")

RelRm(p) ==
  /\ s.pc[p] = "RelRm"
  /\ s' = LET t1 == IF s.lockOn
                      THEN RemoveLock(IF s.lockGen # s.myGen[p]
                                        THEN [s EXCEPT !.leanReleasedOther = TRUE] ELSE s)
                    ELSE s
              r == KReleaseRemoved(t1.lk)
              t2 == [t1 EXCEPT !.lk = r.v]
          IN IF r.e = "done" THEN SetPc(t2, p, "Done") ELSE t2

Next ==
  \/ Tick
  \/ \E p \in Procs :
       \/ StallTick(p) \/ Start(p) \/ CheckFile(p) \/ ComputeAbsent(p) \/ Mkdir(p)
       \/ Stat1(p) \/ Stat2(p) \/ RmStale(p) \/ ProbeWrite(p) \/ ProbeStat(p) \/ Record(p)
       \/ Read(p) \/ Write(p) \/ Release(p) \/ RelStat(p) \/ RelRm(p)

Spec == Init /\ [][Next]_s

(***************************************************************************)
(* The properties and canaries, with ConfigLock.lean's names.              *)
(***************************************************************************)
data_kept == CheckData => ~s.dataLost
distrust_kept ==
  (CheckData /\ TrustFile) =>
    /\ StartExists => s.fileInit = SomeF
    /\ s.committed["lean"] => s.fileLean = SomeF
lean_commit_owned == CheckLock => ~s.leanNotOwned
lean_release_own == CheckLock => ~s.leanReleasedOther
canary_both_commit == Canary = 1 => ~(s.committed["lean"] /\ s.committed["pi"])
canary_takeover == Canary = 2 => ~s.tookOver
canary_pi_overwrites == Canary = 3 => ~s.piOverwrote
probe_changes_stat ==
  Canary = 4 => ~(s.pc["pi"] = "ProbeStat" /\ s.pc["lean"] = "Stat2" /\ ~s.obs["lean"])
probe_changes_record ==
  Canary = 5 => ~(s.pc["pi"] = "ProbeStat" /\ s.pc["lean"] = "Read" /\ s.lockOn
                  /\ s.lockGen = s.myGen["lean"] /\ ~s.leanRec)

\* Veil's deadlock policy (`termination [quiet]`): a state with no successor must be quiet. The
\* TLC configurations turn TLC's own deadlock check off and check this instead.
Done(p) == s.pc[p] \in {"Done", "Failed", "Idle"}
quiet_at_deadlock == (ENABLED Next) \/ (Done("lean") /\ Done("pi"))
=============================================================================
