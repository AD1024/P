/-
EPaxos*: the obligations of the lemma `phase1` (the replies to a `PreAccept`), each with the premises it needs.
-/
import Examples.EPaxos.Basics

namespace EPaxos
open PLean Std.WP

phase1_frame ePreAccept eAccept eAcceptOK eCommit eRecover eRecoverOK eValidate eValidateOK
  eWaiting eDecideAccept eStartRecover

phase1_step eSubmit =>
  have h1 := owners.pa_owner h_owners
  have h2 := owners.ac_start h_owners
  have h3 := voters.preok_known h_voters
  clear_premises
  pverify_auto

phase1_step ePreAcceptOK =>
  have hvo := h_voters
  have h1 := stages.fast_done h_stages
  have h2 := stages.slow_started h_stages
  have hu : ∀ (a : tPa) (x : tId),
      (g.machines dst).fields.Replica_pa.get pl.cid = some a →
      (x ∈ unionOf a.udeps pl.deps ↔ x ∈ a.udeps ∨ x ∈ pl.deps) :=
    fun a x _ => unionOf_mem _ _ _
  clear_premises
  pverify_auto

phase1_step eDecidePreAccept =>
  have h1 := records.rec_pre h_records
  have h2 := records.rec_seen h_records
  have h3 := initial.init_value h_initial
  clear_premises
  pverify_auto

phase1_step eDecideRecover =>
  have h1 := owners.rc_owner h_owners
  clear_premises
  pverify_auto

phase1_step eDecideValidate =>
  have h1 := owners.rc_owner h_owners
  clear_premises
  pverify_auto

phase1_step eWaitCommitted =>
  have h1 := owners.rc_owner h_owners
  clear_premises
  pverify_auto

phase1_step eWaitClear =>
  have h1 := owners.rc_owner h_owners
  clear_premises
  pverify_auto

phase1_step eWaitWaiting =>
  have h1 := owners.rc_owner h_owners
  clear_premises
  pverify_auto

phase1_step eWaitLate =>
  have h1 := owners.rc_owner h_owners
  clear_premises
  pverify_auto

end EPaxos
