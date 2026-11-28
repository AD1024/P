/-
EPaxos*: the obligations of the theorem `safety`. The steps that propose or decide take the
lemmas of `Examples/EPaxos/Agreement.lean` in place of the invariants; the other steps decide
nothing, and `safety` carries over on its own.
-/
import Examples.EPaxos.Agreement

namespace EPaxos
open PLean Std.WP

set_option hygiene false in
/-- The two halves of each of `safety`'s invariants, as hypotheses of their own, in place of
`hT : safety g`. Each of the three concludes a payload equation and a set equation, and the
solvers instantiate such a hypothesis only for a goal that names a member of the sets. -/
scoped macro "safety_halves" : tactic => `(tactic| (
  have dp := fun (l1 : Replica) h1 (l2 : Replica) h2 (k1 k2 : tKey) (a1 a2 : tAc)
      p1 p2 p3 p4 p5 =>
    (safety.decided_proposed hT l1 h1 l2 h2 k1 k2 a1 a2 p1 p2 p3 p4 p5).1
  have dpd := fun (l1 : Replica) h1 (l2 : Replica) h2 (k1 k2 : tKey) (a1 a2 : tAc)
      p1 p2 p3 p4 p5 =>
    (safety.decided_proposed hT l1 h1 l2 h2 k1 k2 a1 a2 p1 p2 p3 p4 p5).2
  have fp := fun (l1 : Replica) h1 (l2 : Replica) h2 (i : tId) (k2 : tKey) (f : tPa) (a2 : tAc)
      p1 p2 p3 p4 =>
    (safety.fast_proposed hT l1 h1 l2 h2 i k2 f a2 p1 p2 p3 p4).1
  have fpd := fun (l1 : Replica) h1 (l2 : Replica) h2 (i : tId) (k2 : tKey) (f : tPa) (a2 : tAc)
      p1 p2 p3 p4 =>
    (safety.fast_proposed hT l1 h1 l2 h2 i k2 f a2 p1 p2 p3 p4).2
  have ag := fun (p : Replica) hp (q : Replica) hq (i : tId) (r1 r2 : tRec) p1 p2 p3 p4 =>
    (safety.agreement hT p hp q hq i r1 r2 p1 p2 p3 p4).1
  have agd := fun (p : Replica) hp (q : Replica) hq (i : tId) (r1 r2 : tRec) p1 p2 p3 p4 =>
    (safety.agreement hT p hp q hq i r1 r2 p1 p2 p3 p4).2
  clear hT))

safety_step eSubmit =>
  safety_halves
  clear_premises
  pverify_auto

safety_step ePreAccept =>
  safety_halves
  clear_premises
  pverify_auto

safety_step ePreAcceptOK =>
  safety_halves
  clear_premises
  pverify_auto

safety_step eAccept =>
  safety_halves
  clear_premises
  pverify_auto

safety_step eAcceptOK =>
  safety_halves
  clear_premises
  pverify_auto

safety_step eCommit =>
  have key := commit_key g (Inv.of_prem hInv) hT ⟨i, src, dst, E.eCommit pl⟩ ⟨pl, rfl⟩ hlog
  simp only [imp_and, forall_and] at key
  safety_halves
  clear_premises
  pverify_auto

safety_step eRecover =>
  safety_halves
  clear_premises
  pverify_auto

safety_step eRecoverOK =>
  safety_halves
  clear_premises
  pverify_auto

safety_step eValidate =>
  safety_halves
  clear_premises
  pverify_auto

safety_step eValidateOK =>
  safety_halves
  clear_premises
  pverify_auto

safety_step eWaiting =>
  safety_halves
  clear_premises
  pverify_auto

safety_step eDecidePreAccept =>
  have key := decide_preaccept_key g (Inv.of_prem hInv) hT dst hst pl
  simp only [imp_and, forall_and] at key
  safety_halves
  clear_premises
  pverify_auto

safety_step eDecideAccept =>
  have key := decide_accept_key g (Inv.of_prem hInv) hT dst hst pl
  simp only [imp_and, forall_and] at key
  safety_halves
  clear_premises
  pverify_auto

safety_step eStartRecover =>
  safety_halves
  clear_premises
  pverify_auto

safety_step eDecideRecover =>
  have key := decide_recover_key g (Inv.of_prem hInv) hT dst hst pl
  simp only [SafeAt] at key
  simp only [imp_and, forall_and] at key
  safety_halves
  clear_premises
  pverify_auto

safety_step eDecideValidate =>
  have key := validating_key g (Inv.of_prem hInv) hT dst hst pl
  simp only [ValidFacts] at key
  simp only [imp_and, forall_and] at key
  safety_halves
  clear_premises
  pverify_auto

safety_step eWaitCommitted =>
  have key := validating_key g (Inv.of_prem hInv) hT dst hst pl.cid
  simp only [ValidFacts] at key
  simp only [imp_and, forall_and] at key
  safety_halves
  clear_premises
  pverify_auto

safety_step eWaitClear =>
  have key := validating_key g (Inv.of_prem hInv) hT dst hst pl
  simp only [ValidFacts] at key
  simp only [imp_and, forall_and] at key
  safety_halves
  clear_premises
  pverify_auto

safety_step eWaitWaiting =>
  have key := validating_key g (Inv.of_prem hInv) hT dst hst pl.cid
  simp only [ValidFacts] at key
  simp only [imp_and, forall_and] at key
  safety_halves
  clear_premises
  pverify_auto

safety_step eWaitLate =>
  have key := validating_key g (Inv.of_prem hInv) hT dst hst pl
  simp only [ValidFacts] at key
  simp only [imp_and, forall_and] at key
  safety_halves
  clear_premises
  pverify_auto

safety_entry Replica =>
  safety_halves
  clear_premises
  pverify_auto

safety_entry Env =>
  safety_halves
  clear_premises
  pverify_auto

end EPaxos
