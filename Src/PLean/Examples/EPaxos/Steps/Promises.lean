/-
EPaxos*: the obligations of the lemma `promises` (what a `RecoverOK` says about its sender), each with the premises it needs.
-/
import Examples.EPaxos.Basics

namespace EPaxos
open PLean Std.WP

promises_frame eSubmit ePreAcceptOK eAccept eAcceptOK eCommit eRecoverOK eValidate eValidateOK
  eWaiting eDecidePreAccept eDecideAccept eDecideRecover eDecideValidate eWaitCommitted eWaitClear
  eWaitWaiting eWaitLate

promises_step ePreAccept =>
  have h1 := records.recok_abal h_records
  clear_premises
  pverify_auto

promises_step eRecover =>
  have h1 := voters.preok_known h_voters
  have h2 := voters.preok_recorded h_voters
  have h3 := voters.preok_deps h_voters
  have h4 := votes.vote_known h_votes
  have h5 := votes.vote_recorded h_votes
  clear_premises
  pverify_auto

promises_step eStartRecover =>
  have h1 := voters.preok_known h_voters
  have h2 := voters.preok_recorded h_voters
  have h3 := voters.preok_deps h_voters
  have h4 := votes.vote_known h_votes
  have h5 := votes.vote_recorded h_votes
  clear_premises
  pverify_auto

end EPaxos
