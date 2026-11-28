/-
EPaxos*: the obligations of the lemma `voters` (what a `PreAcceptOK` says about its sender), each with the premises it needs.
-/
import Examples.EPaxos.Basics

namespace EPaxos
open PLean Std.WP

voters_frame eSubmit ePreAcceptOK eAccept eAcceptOK eCommit eRecover eRecoverOK eValidateOK
  eWaiting eDecidePreAccept eDecideAccept eStartRecover eDecideValidate eWaitCommitted eWaitClear
  eWaitWaiting eWaitLate

voters_step ePreAccept =>
  have h1 := records.preaccept_cmd h_records
  clear_premises
  pverify_auto

voters_step eValidate =>
  have h1 := records.validate_cmd h_records
  clear_premises
  pverify_auto

voters_step eDecideRecover =>
  have h1 := records.rc_pcmd h_records
  clear_premises
  pverify_auto

end EPaxos
