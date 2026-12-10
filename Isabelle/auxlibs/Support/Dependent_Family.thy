theory Dependent_Family
  imports Main
begin

text \<open>A Rocq type family is represented by one HOL universe and indexed carriers.\<close>

locale soft_dependent_family =
  fixes carrier :: "'index \<Rightarrow> 'universe set"
begin

definition dep_fun_wf :: "('index \<Rightarrow> 'universe) \<Rightarrow> bool" where
  "dep_fun_wf f \<longleftrightarrow> (\<forall>i. f i \<in> carrier i)"

definition sigma_wf :: "('index \<times> 'universe) \<Rightarrow> bool" where
  "sigma_wf p \<longleftrightarrow> snd p \<in> carrier (fst p)"

lemma dep_fun_wfD: "dep_fun_wf f \<Longrightarrow> f i \<in> carrier i"
  by (simp add: dep_fun_wf_def)

lemma sigma_wfD: "sigma_wf (i, x) \<Longrightarrow> x \<in> carrier i"
  by (simp add: sigma_wf_def)

lemma fixed_fibre_inj:
  "sigma_wf (i, x) \<Longrightarrow> sigma_wf (i, y) \<Longrightarrow>
   (i, x) = (i, y) \<Longrightarrow> x = y"
  by simp

lemma empty_fibre_has_no_function:
  "carrier i = {} \<Longrightarrow> \<not> dep_fun_wf f"
  by (auto simp: dep_fun_wf_def)

end

text \<open>Representation evidence, not an additional law of a source family.
  Both families below are already represented by HOL carriers. This does not
  construct a universal encoding of arbitrary CIC types.\<close>

definition family_encoding ::
  "('i \<Rightarrow> 'a set) \<Rightarrow> ('i \<Rightarrow> 'b set) \<Rightarrow>
   ('i \<Rightarrow> 'a \<Rightarrow> 'b) \<Rightarrow> ('i \<Rightarrow> 'b \<Rightarrow> 'a) \<Rightarrow> bool" where
  "family_encoding S T encode decode \<longleftrightarrow>
    (\<forall>i. (\<forall>x\<in>S i. encode i x \<in> T i \<and> decode i (encode i x) = x) \<and>
         (\<forall>y\<in>T i. decode i y \<in> S i \<and> encode i (decode i y) = y))"

lemma family_encoding_apply:
  "family_encoding S T encode decode \<Longrightarrow> x \<in> S i \<Longrightarrow>
   encode i x \<in> T i \<and> decode i (encode i x) = x"
  by (auto simp: family_encoding_def)

lemma family_encoding_inverse:
  "family_encoding S T encode decode \<Longrightarrow> family_encoding T S decode encode"
  by (auto simp: family_encoding_def)

lemma family_encoding_injective:
  assumes "family_encoding S T encode decode" "x \<in> S i" "y \<in> S i"
  shows "encode i x = encode i y \<longleftrightarrow> x = y"
  using family_encoding_apply[OF assms(1,2)] family_encoding_apply[OF assms(1,3)]
  by metis

lemma family_encoding_dep_fun:
  "family_encoding S T encode decode \<Longrightarrow>
   soft_dependent_family.dep_fun_wf S f \<Longrightarrow>
   soft_dependent_family.dep_fun_wf T (\<lambda>i. encode i (f i))"
  by (auto simp: family_encoding_def soft_dependent_family.dep_fun_wf_def)

lemma family_encoding_dep_fun_roundtrip:
  "family_encoding S T encode decode \<Longrightarrow>
   soft_dependent_family.dep_fun_wf S f \<Longrightarrow>
   (\<lambda>i. decode i (encode i (f i))) = f"
  by (auto simp: family_encoding_def soft_dependent_family.dep_fun_wf_def intro!: ext)

lemma family_encoding_sigma_roundtrip:
  "family_encoding S T encode decode \<Longrightarrow>
   soft_dependent_family.sigma_wf S (i,x) \<Longrightarrow>
   soft_dependent_family.sigma_wf T (i,encode i x) \<and>
   (i,decode i (encode i x)) = (i,x)"
  by (auto simp: family_encoding_def soft_dependent_family.sigma_wf_def)

lemma family_encoding_empty_iff:
  "family_encoding S T encode decode \<Longrightarrow> (S i = {} \<longleftrightarrow> T i = {})"
  by (auto simp: family_encoding_def)

end
