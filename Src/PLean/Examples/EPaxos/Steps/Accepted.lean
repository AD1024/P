/-
EPaxos*: the obligations of the lemma `accepted` (accepted records and the replies that report them), each with the premises it needs.
-/
import Examples.EPaxos.Basics

namespace EPaxos
open PLean Std.WP

accepted_frame eSubmit ePreAccept ePreAcceptOK eAcceptOK eCommit eRecover eRecoverOK eValidate
  eValidateOK eWaiting eDecideAccept eStartRecover

accepted_step eAccept =>
  have h1 := votes.accept_leader h_votes
  have h2 := votes.accept_sender h_votes
  have h3 := votes.accept_value h_votes
  have h4 := votes.accept_deps h_votes
  have h5 := senders.accept_from h_senders
  clear_premises
  pverify_auto

accepted_step eDecidePreAccept =>
  have hme : dst ∈ replicas := (config.replicas_kind h_config dst).mpr hst
  have h1 := leaders.leader_zero h_leaders
  have h2 := owners.pa_owner h_owners
  have h3 := owners.ac_owner h_owners
  have h4 := stages.slow_started h_stages
  clear_premises
  pverify_auto

accepted_step eDecideRecover =>
  have hme : dst ∈ replicas := (config.replicas_kind h_config dst).mpr hst
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  clear_premises
  pverify_auto

accepted_step eDecideValidate =>
  have hme : dst ∈ replicas := (config.replicas_kind h_config dst).mpr hst
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  clear_premises
  pverify_auto

accepted_step eWaitCommitted =>
  have hme : dst ∈ replicas := (config.replicas_kind h_config dst).mpr hst
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  clear_premises
  pverify_auto

accepted_step eWaitClear =>
  have hme : dst ∈ replicas := (config.replicas_kind h_config dst).mpr hst
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  clear_premises
  pverify_auto

accepted_step eWaitWaiting =>
  have hme : dst ∈ replicas := (config.replicas_kind h_config dst).mpr hst
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  clear_premises
  pverify_auto

accepted_step eWaitLate =>
  have hme : dst ∈ replicas := (config.replicas_kind h_config dst).mpr hst
  have h1 := owners.rc_owner h_owners
  have h2 := owners.ac_owner h_owners
  have h3 := stages.ac_ended h_stages
  clear_premises
  pverify_auto

end EPaxos
