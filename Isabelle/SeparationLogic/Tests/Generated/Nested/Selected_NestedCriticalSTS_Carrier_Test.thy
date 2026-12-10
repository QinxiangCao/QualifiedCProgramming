theory Selected_NestedCriticalSTS_Carrier_Test imports "SimpleC_SL.NestedCriticalSTS" begin

definition empty_N :: "unit critical_STS" where
  "empty_N = \<lparr>critical_STS_state={}, critical_STS_transition=(\<lambda>_ _. True)\<rparr>"
lemma empty_nested_carrier: "nested_critical_state_carrier empty_N = {}"
  by (simp add: nested_critical_state_carrier_def empty_N_def)
interpretation empty_model: NestedCriticalCSL empty_N "\<lambda>(_::unit). {}" "\<lambda>_. ()"
  by unfold_locales (auto simp: empty_nested_carrier)
lemma empty_nested_transition_rejected:
  "\<not> Nested_STS_Operations.nested_critical_transition empty_N a ta b tb"
  using Nested_STS_Operations.nested_transition_carriers[of empty_N a ta b tb]
  by (auto simp: empty_nested_carrier)

definition full_N :: "nat critical_STS" where
  "full_N = \<lparr>critical_STS_state=UNIV, critical_STS_transition=(\<lambda>a b. b=Suc a)\<rparr>"
lemma full_nested_carrier: "nested_critical_state_carrier full_N = UNIV"
  by (simp add: nested_critical_state_carrier_def full_N_def)
interpretation full_model: NestedCriticalCSL full_N id id
  by unfold_locales (simp_all add: full_nested_carrier)

lemma enter_pushes_handler_and_adds_old_depth:
  "Nested_STS_Operations.nested_critical_transition full_N
    \<lparr>handlers_of_NCS=[7],state_of_NCS=0\<rparr> {}
    \<lparr>handlers_of_NCS=[9,7],state_of_NCS=0\<rparr> {1}"
  using Nested_STS_Operations.NCT_enter_critical[where base=full_N and t="{}" and l="[7]" and h=9 and s=0]
  by (simp add: full_N_def)
lemma exit_pops_handler_and_advances_state:
  "Nested_STS_Operations.nested_critical_transition full_N
    \<lparr>handlers_of_NCS=[9,7],state_of_NCS=0\<rparr> {1}
    \<lparr>handlers_of_NCS=[7],state_of_NCS=1\<rparr> {}"
  using Nested_STS_Operations.NCT_exit_critical[where base=full_N and t="{}"
    and l="[7]" and h=9 and ?s1.0=0 and ?s2.0=1]
  by (simp add: full_N_def)
lemma invariant_owns_depth_and_above:
  "InvownedToken (nested_critical_STS_to_STS full_N)
    \<lparr>handlers_of_NCS=[9,7],state_of_NCS=0\<rparr> = {n. 2\<le>n}"
  by (auto simp: nested_critical_STS_to_STS_def full_nested_carrier numeral_2_eq_2)

definition proper_N :: "nat critical_STS" where
  "proper_N = \<lparr>critical_STS_state={0}, critical_STS_transition=(\<lambda>_ _. True)\<rparr>"
definition nested_decode :: "int list set \<Rightarrow> nat nested_critical_state set" where
  "nested_decode X = (\<lambda>hs. \<lparr>handlers_of_NCS=hs,state_of_NCS=0\<rparr>) ` X"
definition nested_encode :: "nat nested_critical_state set \<Rightarrow> int list set" where
  "nested_encode X = handlers_of_NCS ` X"
lemma nested_record_zero:
  "state_of_NCS s=0 \<Longrightarrow> \<lparr>handlers_of_NCS=handlers_of_NCS s,state_of_NCS=0\<rparr> = s"
  for s :: "nat nested_critical_state"
  by (cases s) simp
lemma nested_decode_valid:
  "nested_decode X \<subseteq> nested_critical_state_carrier proper_N"
  by (auto simp: nested_decode_def nested_critical_state_carrier_def proper_N_def)
lemma nested_encode_decode:
  "nested_encode (nested_decode X) = X"
  by (simp add: nested_encode_def nested_decode_def image_image)
lemma nested_decode_encode:
  assumes "X \<subseteq> nested_critical_state_carrier proper_N"
  shows "nested_decode (nested_encode X) = X"
proof -
  have rebuild: "\<And>s. s\<in>X \<Longrightarrow>
    \<lparr>handlers_of_NCS=handlers_of_NCS s,state_of_NCS=0\<rparr> = s"
    by (rule nested_record_zero) (use assms in \<open>auto simp: nested_critical_state_carrier_def proper_N_def\<close>)
  have "(\<lambda>s. \<lparr>handlers_of_NCS=handlers_of_NCS s,state_of_NCS=0\<rparr>) ` X = id ` X"
    by (rule image_cong[OF refl]) (simp add: rebuild)
  then show ?thesis by (simp add: nested_decode_def nested_encode_def image_image)
qed
interpretation proper_model: NestedCriticalCSL proper_N nested_decode nested_encode
  by (unfold_locales; (rule nested_decode_valid | rule nested_decode_encode | rule nested_encode_decode))
lemma illegal_nested_state_rejected:
  "\<not> Nested_STS_Operations.nested_critical_transition proper_N
    \<lparr>handlers_of_NCS=[],state_of_NCS=1\<rparr> ta b tb"
  using Nested_STS_Operations.nested_transition_carriers[of proper_N
    "\<lparr>handlers_of_NCS=[],state_of_NCS=1\<rparr>" ta b tb]
  by (auto simp: nested_critical_state_carrier_def proper_N_def)


ML \<open>
  val facts = [@{thm empty_nested_transition_rejected},
    @{thm enter_pushes_handler_and_adds_old_depth},
    @{thm exit_pops_handler_and_advances_state}, @{thm invariant_owns_depth_and_above}];
  val _ = if null ((Thm_Deps.all_oracles o map (Thm.transfer @{theory})) facts) then () else error "nested carrier oracle";
  val defs = [@{thm nested_critical_STS_to_STS_def},
    @{thm nested_critical_STS_to_STS_def.sts_def}, @{thm NestedCriticalCSL_Operations.Critical_def}];
  val _ = List.app (fn th => if Thm.nprems_of th=0 then ()
    else error "nested computation acquired semantic laws") defs;
  val _ = export_sts_source @{theory} "NestedCriticalSTS"
    [@{locale nested_critical_STS_def}, @{locale nested_critical_STS_to_STS_def}, @{locale NestedCriticalCSL}];
\<close>
end
