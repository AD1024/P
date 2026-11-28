/-
EPaxos*: the obligations of the lemma `recovery` (the replies to a `Recover`), each with the premises it needs.
-/
import Examples.EPaxos.Basics

namespace EPaxos
open PLean Std.WP

recovery_frame eSubmit ePreAccept ePreAcceptOK eAccept eAcceptOK eCommit eRecover eValidate
  eValidateOK eWaiting eDecidePreAccept eDecideAccept eDecideRecover eDecideValidate
  eWaitCommitted eWaitClear eWaitWaiting eWaitLate

recovery_step eStartRecover =>
  have h1 := promises.promise_recorded h_promises
  have h2 := promises.promise_known h_promises
  have h3 := records.rec_abal h_records
  clear_premises
  pverify_auto

recovery_step eRecoverOK =>
  have h1 := promises.promise_unique h_promises
  have h2 := promises.promise_unique_dep h_promises
  have h3 := promises.promise_unique_init h_promises
  have h4 := records.recok_top h_records
  clear_premises
  pverify_auto

end EPaxos
