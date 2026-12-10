theory Selected_ConAssertion_Carrier_Test imports "SimpleC_SL.ConAssertion" begin

definition ordinary_S :: "(bool,nat,bool set) STS" where
  "ordinary_S = \<lparr>token=UNIV, STS_state=UNIV, Transition=(\<lambda>_ _. False), InvownedToken=(\<lambda>_. {})\<rparr>"
interpretation ordinary: STS_Representation ordinary_S id id id id
  unfolding ordinary_S_def by unfold_locales auto

lemma naive_memory_unit:
  "naive.state_empty x \<longleftrightarrow> mem_empty (s_mem x)" for x :: "(unit,unit) Lstate"
  by (simp add: naive.state_empty_def naive.Tokens.rep_empty_def naive.States.rep_full_def)
lemma naive_no_extra_sets:
  "s_STS x = () \<and> s_token x = ()" for x :: "(unit,unit) Lstate"
  by simp
lemma ordinary_unit:
  "ordinary.state_join x ordinary.empty_state x"
  by (rule ordinary.state_join_unit)
lemma naive_unit:
  "naive.state_join x naive.empty_state x"
  by (rule naive.state_join_unit)

ML \<open>
val facts = Global_Theory.all_thms_of @{theory} false
  |> filter (fn ((n,_),_) => String.isPrefix "ConAssertion." n);
val _ = if null ((Thm_Deps.all_oracles o map (Thm.transfer @{theory})) (map #2 facts)) then () else error "STS core oracle";
\<close>
end
