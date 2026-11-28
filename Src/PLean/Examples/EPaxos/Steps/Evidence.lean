/-
EPaxos*: the obligations of the lemma `evidence` (how a recovery ended), each with the premises it needs.
-/
import Examples.EPaxos.Basics

namespace EPaxos
open PLean Std.WP

evidence_frame eSubmit ePreAccept ePreAcceptOK eAccept eAcceptOK eCommit eRecover eRecoverOK
  eValidate eValidateOK eWaiting eDecidePreAccept eDecideAccept eStartRecover eDecideRecover
  eDecideValidate eWaitCommitted eWaitClear eWaitWaiting eWaitLate

end EPaxos
