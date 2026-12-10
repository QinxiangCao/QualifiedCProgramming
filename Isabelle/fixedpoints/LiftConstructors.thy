theory LiftConstructors
  imports "Proper_Support.Proper_Relations"
begin

unbundle proper_relation_syntax


definition lift_fun0 :: "'b \<Rightarrow> 'a \<Rightarrow> 'b" where
  "lift_fun0 f = (\<lambda>_. f)"

definition lift_fun1 :: "('b \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "lift_fun1 f x a = f (x a)"

definition lift_fun2 ::
  "('b \<Rightarrow> 'b \<Rightarrow> 'b) \<Rightarrow>
   ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "lift_fun2 f x y a = f (x a) (y a)"

definition lift_binder ::
  "((nat \<Rightarrow> 'b) \<Rightarrow> 'b) \<Rightarrow>
   (nat \<Rightarrow> 'a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "lift_binder f xs a = f (\<lambda>n. xs n a)"

definition lift_rel1 :: "('b \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "lift_rel1 P x \<longleftrightarrow> (\<forall>a. P (x a))"

definition lift_rel2 ::
  "('b \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow>
   ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "lift_rel2 P x y \<longleftrightarrow> (\<forall>a. P (x a) (y a))"

definition lift_set_summary ::
  "(('b \<Rightarrow> bool) \<Rightarrow> 'b) \<Rightarrow>
   (('a \<Rightarrow> 'b) \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "lift_set_summary F X a = F (\<lambda>b. \<exists>f. X f \<and> f a = b)"

lemma lift_fun2_proper:
  assumes proper: "Proper (R1 \<Rightarrow>\<^sub>r (R2 \<Rightarrow>\<^sub>r R3)) f"
  shows "Proper ((lift_rel2 R1) \<Rightarrow>\<^sub>r ((lift_rel2 R2) \<Rightarrow>\<^sub>r (lift_rel2 R3))) (lift_fun2 f)"
  using proper unfolding Proper_def respectful_def lift_rel2_def lift_fun2_def by blast

unbundle no proper_relation_syntax

end
