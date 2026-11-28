/-
EPaxos*: the obligations of the lemma `decisions` (where a committed value comes from), each with the premises it needs.
-/
import Examples.EPaxos.Basics

namespace EPaxos
open PLean Std.WP

decisions_frame eSubmit ePreAccept ePreAcceptOK eAccept eAcceptOK eCommit eRecover eRecoverOK
  eValidate eValidateOK eWaiting eDecidePreAccept eDecideAccept eStartRecover eDecideRecover
  eDecideValidate eWaitCommitted eWaitClear eWaitWaiting eWaitLate

end EPaxos
