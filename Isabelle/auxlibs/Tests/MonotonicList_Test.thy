theory MonotonicList_Test
  imports AUXLib.MonotonicList
begin

lemma empty_and_singleton:
  "mono_inc [] \<and> mono_nondec [] \<and> mono_dec [] \<and> mono_noninc []"
  "mono_inc [x] \<and> mono_nondec [x] \<and> mono_dec [x] \<and> mono_noninc [x]"
  by (simp_all add: mono_inc_nil mono_nondec_nil mono_dec_nil mono_noninc_nil
    mono_inc_single mono_nondec_single mono_dec_single mono_noninc_single)

lemma strict_and_weak_are_distinct:
  "mono_nondec [2,2] \<and> mono_noninc [2,2] \<and> \<not> mono_inc [2,2] \<and> \<not> mono_dec [2,2]"
  by (simp add: mono_nondec_cons mono_noninc_cons mono_inc_cons mono_dec_cons
      mono_inc_nil mono_nondec_nil mono_dec_nil mono_noninc_nil)

lemma signed_examples:
  "mono_inc [-3,-1,2] \<and> mono_nondec [-3,-1,2]"
  "mono_dec [3,0,-2] \<and> mono_noninc [3,0,-2]"
  "\<not> mono_nondec [0,-1] \<and> \<not> mono_noninc [-1,0]"
  by (simp_all add: mono_nondec_cons mono_noninc_cons mono_inc_cons mono_dec_cons
      mono_inc_nil mono_nondec_nil mono_dec_nil mono_noninc_nil)

lemma arbitrary_default:
  "(\<forall>i. 0 \<le> i \<and> i < Zlength xs \<longrightarrow> P (Znth i xs d1)) \<longleftrightarrow>
    (\<forall>i. 0 \<le> i \<and> i < Zlength xs \<longrightarrow> P (Znth i xs d2))"
  using Forall_Znth[of P xs d1] Forall_Znth[of P xs d2] by blast

lemma boolean_carrier:
  "\<forall>i. 0 \<le> i \<and> i < Zlength [True] \<longrightarrow> Znth i [True] False"
  using Forall_Znth[of id "[True]" False] by simp

definition only_next :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "only_next x y \<longleftrightarrow> y = x+1"

lemma arbitrary_relation_has_no_extra_laws:
  "mono_chain only_next [1]"
  "mono_chain only_next [1,2]"
  "\<not> mono_chain only_next [1,2,3]"
  "\<not> only_next 1 1"
  "only_next 1 2 \<and> only_next 2 3 \<and> \<not> only_next 1 3"
  by (simp_all add: mono_chain_cons_iff mono_chain_nil only_next_def)

lemma append_requires_cross_pairs:
  "mono_chain (<) [1,3] \<and> mono_chain (<) [2,4] \<and> \<not> mono_chain (<) ([1,3]@[2,4])"
  by (simp add: mono_chain_cons_iff mono_chain_nil)



end
