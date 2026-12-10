theory SetsDomain_Test
  imports SetsClass.SetsDomain_Classic
begin

lemma prop_general_operations:
  "Sets.general_union id id (\<lambda>P Q x. P x \<and> Q x) Ex (\<lambda>P. P) \<and>
   Sets.general_intersect id id (\<lambda>P Q x. P x \<longrightarrow> Q x) All (\<lambda>P. P)"
  by (auto simp: Sets.general_union_def Sets.general_intersect_def)

lemma source_derived_general_operations:
  "Sets.general_union id id (\<lambda>P Q x. P x \<and> Q x) Ex X =
      (\<exists>x. X x \<and> x)"
  "Sets.general_intersect id id (\<lambda>P Q x. P x \<longrightarrow> Q x) All X =
      (\<forall>x. X x \<longrightarrow> x)"
  by (simp_all add: Sets.general_union_def Sets.general_intersect_def
      fun_eq_iff)

interpretation Nat_Aux: SETS_Aux
  "(id :: (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> bool)" id
  "(\<lambda>P Q n. P n \<and> Q n)" "(\<lambda>P Q n. P n \<longrightarrow> Q n)"
  All Ex "(\<lambda>P _. P)" "(\<lambda>P Q n. P n \<longrightarrow> Q n)"
  by unfold_locales

interpretation Bool_Aux: SETS_Aux
  "(id :: (bool \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> bool)" id
  "(\<lambda>P Q b. P b \<and> Q b)" "(\<lambda>P Q b. P b \<longrightarrow> Q b)"
  All Ex "(\<lambda>P _. P)" "(\<lambda>P Q b. P b \<longrightarrow> Q b)"
  by unfold_locales

lemma aux_index_types_are_distinct:
  "Ex ((id :: (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> bool) (\<lambda>n. n = 0))"
  "All ((id :: (bool \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> bool) (\<lambda>b. b \<or> \<not>b))"
  by auto

context lift_SETS_Aux_Context
begin

lemma lift_aux_keeps_T0_independent:
  "lift_Qaux X a = Qaux X"
  "lift_Paux F a = Paux (\<lambda>x. F x a)"
  by (simp_all add: lift_Qaux_def lift_Paux_def)

end

lemma indexed_types_remain_independent:
  "Sets.lift_indexed_union (\<lambda>P. \<exists>i. P i)
      (\<lambda>(_::nat) (_::unit). True) () \<and>
   Sets.lift_indexed_intersect (\<lambda>P. \<forall>i. P i)
      (\<lambda>(_::bool) (_::unit). True) ()"
  by (simp add: Sets.lift_indexed_union_def Sets.lift_indexed_intersect_def)

lemma prop_aux_quantifiers:
  "(\<exists>n::nat. n = 0) \<and> (\<forall>b::bool. b \<or> \<not>b)"
  by auto

context SETS_Properties
begin

interpretation general_laws_are_derived: SETS_General_Properties
  full empty prop_inj complement intersect union indexed_intersect indexed_union
  equiv included Qaux Paux conj_aux imply_aux forall_aux exists_aux inj_aux derives_aux
  by unfold_locales

lemma general_union_interface_closed:
  "X x \<Longrightarrow> included x (general_union X)"
  "(\<And>x. X x \<Longrightarrow> included x y) \<Longrightarrow> included (general_union X) y"
  by (auto intro: Sets_included_general_union Sets_general_union_included)

end

end
