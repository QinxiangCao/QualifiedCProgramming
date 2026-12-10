theory reachable_basic
  imports graph_basic Graph_Syntax
begin

context Graph
begin

definition step :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "step g x y \<longleftrightarrow> (\<exists>e. step_aux g e x y)"

definition reachable :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "reachable g x y \<longleftrightarrow> rtranclp (step g) x y"

definition connected :: "'g \<Rightarrow> bool" where
  "connected g \<longleftrightarrow> (\<forall>x y. vvalid g x \<longrightarrow> vvalid g y \<longrightarrow> reachable g x y)"

lemma step_trivial: "step_aux g e x y \<Longrightarrow> step g x y"
  unfolding step_def by blast

lemma step_rt: "step g x y \<Longrightarrow> reachable g x y"
  unfolding reachable_def by (rule r_into_rtranclp)

end

context StepValid
begin

lemma step_vvalid: "step g x y \<Longrightarrow> vvalid g x \<and> vvalid g y"
  unfolding step_def using step_vvalid1 step_vvalid2 by blast

lemma reachable_vvalid:
  assumes N: "x \<noteq> y" and R: "reachable g x y"
  shows "vvalid g x \<and> vvalid g y"
proof -
  have P: "rtranclp (step g) x y" using R unfolding reachable_def .
  have X: "vvalid g x"
    using P N by (cases rule: converse_rtranclpE) (auto dest: step_vvalid)
  have Y: "vvalid g y"
    using P N by (cases rule: rtranclp.cases) (auto dest: step_vvalid)
  show ?thesis using X Y by blast
qed

end

context Graph
begin

lemma step_reachable_reachable:
  "step g x y \<Longrightarrow> reachable g y z \<Longrightarrow> reachable g x z"
  unfolding reachable_def by (rule converse_rtranclp_into_rtranclp)

lemma reachable_step_reachable:
  "reachable g x y \<Longrightarrow> step g y z \<Longrightarrow> reachable g x z"
  unfolding reachable_def by (rule rtranclp.rtrancl_into_rtrancl)

lemma reachable_trans:
  "reachable g x y \<Longrightarrow> reachable g y z \<Longrightarrow> reachable g x z"
  unfolding reachable_def by (rule rtranclp_trans)

lemma reachable_step_not_reachable:
  "reachable g s x \<Longrightarrow> \<not> reachable g s y \<Longrightarrow> \<not> step g x y"
  using reachable_step_reachable by blast

lemma reachable_1n:
  "reachable g x y \<Longrightarrow> (\<exists>z. step g x z \<and> reachable g z y) \<or> x = y"
  unfolding reachable_def by (auto elim: converse_rtranclpE)

end
end
