theory Trace_Logic_Test
  imports TraceLib.TraceLogic
begin

unbundle trace_syntax

lemma lift_zero_uses_saturating_subtraction:
  "lift (\<lambda>(t::nat,s::int). t=7 \<and> s=9) [(7,9)] 0"
  by (simp add: lift_def)

lemma same_position_before:
  "[(7::nat,9::int)] \<Turnstile>\<^sub>t before (\<up>\<^sub>t (t\<up> 7)) (\<up>\<^sub>t (t\<up> 7))"
  unfolding last_satisfy_def before_def lift_def tAtom_def
  by (intro exI[where x=1]) auto

lemma same_position_not_before_eq:
  "\<not> ([(7::nat,9::int)] \<Turnstile>\<^sub>t before_eq (\<up>\<^sub>t (t\<up> 7)) (\<up>\<^sub>t (t\<up> 7)))"
  by (rule not_before_eq_refl)

lemma duplicate_positions_not_once:
  "\<not> ([(7::nat,9::int),(7,9)] \<Turnstile>\<^sub>t have_once (\<up>\<^sub>t (t\<up> 7)))"
proof
  assume H: "[(7::nat,9::int),(7,9)] \<Turnstile>\<^sub>t have_once (\<up>\<^sub>t (t\<up> 7))"
  have A: "1\<le>(1::nat) \<and> 1\<le>length [(7::nat,9::int),(7,9)] \<and> lift (tAtom 7) [(7,9),(7,9)] 1"
    by (simp add: lift_def tAtom_def)
  have B: "1\<le>(2::nat) \<and> 2\<le>length [(7::nat,9::int),(7,9)] \<and> lift (tAtom 7) [(7,9),(7,9)] 2"
    by (simp add: lift_def tAtom_def)
  have "(1::nat)=2" using H A B unfolding last_satisfy_def have_once_def by blast
  then show False by simp
qed

lemma empty_always_not_eventually:
  "([]::(nat\<times>int)list) \<Turnstile>\<^sub>t alw P \<and> \<not> ([] \<Turnstile>\<^sub>t have Q)"
  by (simp add: nil_alw not_nil_have)

end
