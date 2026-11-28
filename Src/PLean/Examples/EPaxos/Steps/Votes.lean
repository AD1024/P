/-
EPaxos*: the obligations of the lemma `votes` (`Accept`s and votes), each with the premises it needs.
-/
import Examples.EPaxos.Basics

namespace EPaxos
open PLean Std.WP

votes_frame eSubmit ePreAccept ePreAcceptOK eAcceptOK eRecoverOK eValidate eValidateOK eWaiting
  eDecideAccept eStartRecover

votes_step eAccept =>
  have h1 := records.rec_bal h_records
  clear_premises
  pverify_auto

votes_step eCommit =>
  have h1 := records.rec_bal h_records
  clear_premises
  pverify_auto

votes_step eRecover =>
  have h1 := records.rec_bal h_records
  have h2 := owners.ac_recovery h_owners
  clear_premises
  pverify_auto

votes_step eDecidePreAccept =>
  have h1 := leaders.leader_zero h_leaders
  have h2 := owners.pa_owner h_owners
  have h3 := owners.ac_owner h_owners
  have h4 := stages.slow_started h_stages
  clear_premises
  pverify_auto

votes_step eDecideRecover =>
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  have h4 := records.rec_bal h_records
  clear_premises
  pverify_auto

votes_step eDecideValidate =>
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  have h4 := records.rec_bal h_records
  clear_premises
  pverify_auto

votes_step eWaitCommitted =>
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  have h4 := records.rec_bal h_records
  clear_premises
  pverify_auto

votes_step eWaitClear =>
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  have h4 := records.rec_bal h_records
  clear_premises
  pverify_auto

votes_step eWaitWaiting =>
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  have h4 := records.rec_bal h_records
  clear_premises
  pverify_auto

votes_step eWaitLate =>
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  have h4 := records.rec_bal h_records
  clear_premises
  pverify_auto

end EPaxos
