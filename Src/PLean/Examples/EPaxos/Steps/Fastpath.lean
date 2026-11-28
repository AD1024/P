/-
EPaxos*: the obligations of the lemma `fastpath` (the initial coordinator after the fast path), each with the premises it needs.
-/
import Examples.EPaxos.Basics

namespace EPaxos
open PLean Std.WP

fastpath_frame eSubmit ePreAccept ePreAcceptOK eAccept eAcceptOK eCommit eRecover eRecoverOK
  eValidate eValidateOK eWaiting eDecidePreAccept eDecideAccept eStartRecover eDecideRecover
  eDecideValidate eWaitCommitted eWaitClear eWaitWaiting eWaitLate

end EPaxos
