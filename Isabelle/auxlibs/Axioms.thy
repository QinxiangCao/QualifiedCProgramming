theory Axioms
  imports "./Support/Dependent_Family"
begin

lemma functional_extensionality:
  "(\<And>x. f x = g x) \<Longrightarrow> f = g"
  by (rule ext)

context soft_dependent_family
begin
lemma functional_extensionality_dependent:
  "dep_fun_wf f \<Longrightarrow> dep_fun_wf g \<Longrightarrow>
   (\<And>x. f x = g x) \<Longrightarrow> f = g"
  by (rule functional_extensionality)
end

lemma propositional_extensionality:
  "(P \<longleftrightarrow> Q) \<Longrightarrow> P = Q"
  by blast

lemma fun_ext1:
  "(\<And>a. f a = g a) \<Longrightarrow> f = g"
  by (rule ext)

lemma fun_ext2:
  "(\<And>a b. f a b = g a b) \<Longrightarrow> f = g"
  by (intro ext)

lemma fun_ext3:
  "(\<And>a b c. f a b c = g a b c) \<Longrightarrow> f = g"
  by (intro ext)

lemma fun_ext4:
  "(\<And>a b c d. f a b c d = g a b c d) \<Longrightarrow> f = g"
  by (intro ext)

lemma pred_ext1:
  "(\<And>a. P a \<longleftrightarrow> Q a) \<Longrightarrow> P = Q"
  by (intro ext, blast)

lemma pred_ext2:
  "(\<And>a b. P a b \<longleftrightarrow> Q a b) \<Longrightarrow> P = Q"
  by (intro ext, blast)

lemma pred_ext3:
  "(\<And>a b c. P a b c \<longleftrightarrow> Q a b c) \<Longrightarrow> P = Q"
  by (intro ext, blast)

lemma pred_ext4:
  "(\<And>a b c d. P a b c d \<longleftrightarrow> Q a b c d) \<Longrightarrow> P = Q"
  by (intro ext, blast)

end
