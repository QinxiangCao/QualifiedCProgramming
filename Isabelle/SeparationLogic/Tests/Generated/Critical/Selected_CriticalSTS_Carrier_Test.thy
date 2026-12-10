theory Selected_CriticalSTS_Carrier_Test imports "SimpleC_SL.CriticalSTS" begin

definition empty_C :: "unit critical_STS" where
  "empty_C = \<lparr>critical_STS_state={}, critical_STS_transition=(\<lambda>_ _. True)\<rparr>"
lemma empty_state_carrier: "critical_state_carrier empty_C = {}"
  by (simp add: critical_state_carrier_def empty_C_def)
lemma empty_transition_rejected: "\<not> Critical_STS_Operations.critical_transition empty_C a ta b tb"
  using Critical_STS_Operations.critical_transition_carriers[of empty_C a ta b tb]
  by (auto simp: empty_state_carrier)
interpretation empty_model: CriticalCSL empty_C "\<lambda>(_::unit). {}" "\<lambda>_. ()"
  by unfold_locales (auto simp: empty_state_carrier)

definition full_C :: "nat critical_STS" where
  "full_C = \<lparr>critical_STS_state=UNIV, critical_STS_transition=(\<lambda>a b. b=Suc a)\<rparr>"
lemma full_state_carrier: "critical_state_carrier full_C = UNIV"
  by (auto simp: critical_state_carrier_def full_C_def; case_tac x; auto)
interpretation full_model: CriticalCSL full_C id id
  by unfold_locales (simp_all add: full_state_carrier)
lemma enter_has_source_token_direction:
  "Critical_STS_Operations.critical_transition full_C (outside_state 0) {} (inside_state 0) UNIV"
  by (rule Critical_STS_Operations.CT_enter_critical) (simp add: full_C_def)
lemma exit_has_source_state_direction:
  "Critical_STS_Operations.critical_transition full_C (inside_state 0) UNIV (outside_state 1) {}"
  by (rule Critical_STS_Operations.CT_exit_critical) (simp_all add: full_C_def)

definition proper_C :: "nat critical_STS" where
  "proper_C = \<lparr>critical_STS_state={0}, critical_STS_transition=(\<lambda>_ _. True)\<rparr>"
definition proper_decode :: "bool set \<Rightarrow> nat critical_state set" where
  "proper_decode X = (if False\<in>X then {inside_state 0} else {}) \<union>
    (if True\<in>X then {outside_state 0} else {})"
definition proper_encode :: "nat critical_state set \<Rightarrow> bool set" where
  "proper_encode X = {b. if b then outside_state 0\<in>X else inside_state 0\<in>X}"
interpretation proper_model: CriticalCSL proper_C proper_decode proper_encode
  by (unfold_locales;
    auto simp: proper_C_def critical_state_carrier_def proper_decode_def proper_encode_def
      split: if_splits; metis (full_types) bool.exhaust)
lemma illegal_source_state_rejected:
  "\<not> Critical_STS_Operations.critical_transition proper_C (outside_state 1) {} (inside_state 1) UNIV"
  using Critical_STS_Operations.critical_transition_carriers[of proper_C "outside_state 1" "{}" "inside_state 1" UNIV]
  by (auto simp: critical_state_carrier_def proper_C_def)
lemma invalid_owned_token_normalized:
  "InvownedToken (critical_STS_to_STS proper_C) (outside_state 1) = {}"
  by (simp add: critical_STS_to_STS_def critical_state_carrier_def proper_C_def)
lemma source_owned_tokens:
  "InvownedToken (critical_STS_to_STS full_C) (inside_state 0) = {} \<and>
   InvownedToken (critical_STS_to_STS full_C) (outside_state 0) = UNIV"
  by (simp add: critical_STS_to_STS_def full_state_carrier)


ML \<open>
  val facts = [@{thm empty_transition_rejected}, @{thm illegal_source_state_rejected},
    @{thm enter_has_source_token_direction}, @{thm exit_has_source_state_direction}];
  val _ = if null ((Thm_Deps.all_oracles o map (Thm.transfer @{theory})) facts) then () else error "critical carrier oracle";
  val defs = [@{thm critical_STS_to_STS_def},
    @{thm critical_STS_to_STS_def.sts_def},
    @{thm CriticalCSL_Operations.InsideCritical_def},
    @{thm CriticalCSL_Operations.OutsideCritical_def}];
  val _ = List.app (fn th => if Thm.nprems_of th=0 then ()
    else error "critical computation acquired semantic laws") defs;
  val _ = export_sts_source @{theory} "CriticalSTS"
    [@{locale critical_STS_def}, @{locale critical_STS_to_STS_def}, @{locale CriticalCSL}];
\<close>
end
