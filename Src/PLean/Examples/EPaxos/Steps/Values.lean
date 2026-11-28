/-
EPaxos*: the obligations of the lemma `values` (payloads other than `⊥` and `Nop`), each with the premises it needs.
-/
import Examples.EPaxos.Basics

namespace EPaxos
open PLean Std.WP

values_frame eSubmit ePreAccept ePreAcceptOK eAccept eAcceptOK eCommit eRecover eRecoverOK
  eValidate eValidateOK eWaiting eDecidePreAccept eDecideAccept eStartRecover eDecideRecover
  eDecideValidate eWaitCommitted eWaitClear eWaitWaiting eWaitLate

end EPaxos
