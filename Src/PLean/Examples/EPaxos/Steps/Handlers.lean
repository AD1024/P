/-
EPaxos*: no step fails, and `Env` receives no message.
-/
import Examples.EPaxos.Basics

namespace EPaxos
open PLean Std.WP

/-! ## Messages go to replicas

`Env` handles no event: each kind of message goes to a replica (`routing`). -/

open Lean in
set_option hygiene false in
/-- `env_never ev by h`: `Env` never receives `ev`, by the invariant `h` of `routing`. -/
local macro "env_never " ev:ident " by " h:ident : command =>
  let n := ev.getId
  `(@[pverifyProof] theorem $(mkIdent (`Env.Run ++ n.appendAfter "_never")) :
      ∀ (g : GW) (i : Nat) (src dst : MachineRef) (pl : $(mkIdent (n.appendAfter "_payload"))),
        Framework g → g.error = none → AllInv g →
        g.net i = some { src := src, dst := dst, ev := $(mkIdent (`E ++ n)) pl } →
        g.log i = some { src := src, dst := dst, ev := $(mkIdent (`E ++ n)) pl } →
        i < g.clock → (g.machines dst).state = some S.Env_Run →
        (g.machines dst).pending = none → (g.machines dst).waiting = none →
        (g.machines dst).halted = false → False := by
      intro g i src dst pl _ _ hAll _ hlog _ hst _ _ _
      have h1 := $(mkIdent (`routing ++ h.getId)) hAll.2.2.1
        ⟨i, src, dst, $(mkIdent (`E ++ n)) pl⟩ ⟨pl, rfl⟩ hlog
      have h2 : (g.machines dst).state = some S.Replica_Run :=
        (config.replicas_kind hAll.1 dst).mp h1
      rw [hst] at h2
      cases h2)

env_never eSubmit by submit_to
env_never ePreAccept by preaccept_to
env_never ePreAcceptOK by preacceptok_to
env_never eAccept by accept_to
env_never eAcceptOK by acceptok_to
env_never eCommit by commit_to
env_never eRecover by recover_to
env_never eRecoverOK by recoverok_to
env_never eValidate by validate_to
env_never eValidateOK by validateok_to
env_never eWaiting by waiting_to
env_never eDecidePreAccept by decide_preaccept_to
env_never eDecideAccept by decide_accept_to
env_never eStartRecover by start_recover_to
env_never eDecideRecover by decide_recover_to
env_never eDecideValidate by decide_validate_to
env_never eWaitCommitted by wait_committed_to
env_never eWaitClear by wait_clear_to
env_never eWaitWaiting by wait_waiting_to
env_never eWaitLate by wait_late_to

/-! ## No step fails

A step fails only by sending to no machine. Every target is a replica (`config`,
`senders`); the other invariants are left out of the solvers' queries. -/

open Lean in
set_option hygiene false in
/-- `replica_safe ev`: a Replica's step on `ev` does not fail. -/
local macro "replica_safe " ev:ident : command =>
  let n := ev.getId
  `(set_option maxHeartbeats 4000000 in
    @[pverifyProof] theorem $(mkIdent (`Replica.Run ++ n.appendAfter "_safe")) :
      ∀ (g : GW) (i : Nat) (src dst : MachineRef) (pl : $(mkIdent (n.appendAfter "_payload"))),
        Framework g → g.error = none → AllInv g →
        g.net i = some { src := src, dst := dst, ev := $(mkIdent (`E ++ n)) pl } →
        g.log i = some { src := src, dst := dst, ev := $(mkIdent (`E ++ n)) pl } →
        i < g.clock → (g.machines dst).state = some S.Replica_Run →
        (g.machines dst).pending = none → (g.machines dst).waiting = none →
        (g.machines dst).halted = false →
        RunSafe (GWorld.consume g i) dst (g.machines dst)
          ($(mkIdent (`Replica.Run ++ n.appendAfter "_handler")) pl) := by
      intro g i src dst pl hF hE hAll hnet hlog hi hst
      obtain ⟨hc, hsd, -⟩ := hAll
      pverify_auto)

replica_safe eSubmit
replica_safe ePreAccept
replica_safe ePreAcceptOK
replica_safe eAccept
replica_safe eAcceptOK
replica_safe eCommit
replica_safe eRecover
replica_safe eRecoverOK
replica_safe eValidate
replica_safe eValidateOK
replica_safe eWaiting
replica_safe eDecidePreAccept
replica_safe eDecideAccept
replica_safe eStartRecover
replica_safe eDecideRecover
replica_safe eDecideValidate
replica_safe eWaitCommitted
replica_safe eWaitClear
replica_safe eWaitWaiting
replica_safe eWaitLate

@[pverifyProof] theorem Replica.Run.entry_safe :
    ∀ (g : GW) (m : MachineRef) (arg : G),
      Framework g → g.error = none → AllInv g →
        (g.machines m).state = some S.Replica_Run → (g.machines m).pending = some arg →
        (g.machines m).halted = false →
        RunSafe g m { g.machines m with pending := none } (Replica.Run.entry arg) := by
  intro g m arg hF hE hAll
  obtain ⟨hc, hsd, -⟩ := hAll
  pverify_auto

@[pverifyProof] theorem Env.Run.entry_safe :
    ∀ (g : GW) (m : MachineRef) (arg : G),
      Framework g → g.error = none → AllInv g →
        (g.machines m).state = some S.Env_Run → (g.machines m).pending = some arg →
        (g.machines m).halted = false →
        RunSafe g m { g.machines m with pending := none } (Env.Run.entry arg) := by
  intro g m arg hF hE hAll
  obtain ⟨hc, hsd, -⟩ := hAll
  pverify_auto

end EPaxos
