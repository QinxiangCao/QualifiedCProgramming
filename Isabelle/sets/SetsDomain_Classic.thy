theory SetsDomain_Classic
  imports "./SetsDomain"
begin

locale SETS_Classical_Properties = SETS_Properties full empty prop_inj complement
    intersect union indexed_intersect indexed_union equiv included
    Qaux Paux conj_aux imply_aux forall_aux exists_aux inj_aux derives_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and Qaux :: "('t \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('t \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't \<Rightarrow> bool" +
  assumes Sets_union_complement_self:
    "equiv (union x (complement x)) full"

interpretation Prop_SETS_Classical_Properties:
  SETS_Classical_Properties True False id Not "(\<and>)" "(\<or>)"
    "\<lambda>P. \<forall>i. P i" "\<lambda>P. \<exists>i. P i"
    "(\<longleftrightarrow>)" "(\<longrightarrow>)"
    id id "\<lambda>P Q x. P x \<and> Q x" "\<lambda>P Q x. P x \<longrightarrow> Q x"
    All Ex "\<lambda>P _. P" "\<lambda>P Q x. P x \<longrightarrow> Q x"
  by standard auto

context SETS_Classical_Properties
begin

context
  fixes LQaux :: "(('a \<Rightarrow> 't) \<Rightarrow> bool) \<Rightarrow> 'aux"
    and LPaux :: "(('a \<Rightarrow> 't) \<Rightarrow> ('a \<Rightarrow> 't)) \<Rightarrow> 'aux"
    and Lconj :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and Limply :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and Lforall :: "'aux \<Rightarrow> ('a \<Rightarrow> 't)"
    and Lexists :: "'aux \<Rightarrow> ('a \<Rightarrow> 't)"
    and Linj :: "('a \<Rightarrow> 't) \<Rightarrow> 'aux"
    and Lderives :: "'aux \<Rightarrow> 'aux \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> bool"
  assumes lift_properties:
    "SETS_Properties lift_full lift_empty lift_prop_inj lift_complement
      lift_intersect lift_union lift_indexed_intersect lift_indexed_union
      lift_equiv lift_included LQaux LPaux Lconj Limply Lforall Lexists Linj Lderives"
begin

lemma lift_SETS_Classical_Properties:
  "SETS_Classical_Properties lift_full lift_empty lift_prop_inj lift_complement
    lift_intersect lift_union lift_indexed_intersect lift_indexed_union
    lift_equiv lift_included LQaux LPaux Lconj Limply Lforall Lexists Linj Lderives"
  unfolding SETS_Classical_Properties_def
proof (intro conjI)
  show "SETS_Properties lift_full lift_empty lift_prop_inj lift_complement
      lift_intersect lift_union lift_indexed_intersect lift_indexed_union
      lift_equiv lift_included LQaux LPaux Lconj Limply Lforall Lexists Linj Lderives"
    by (rule lift_properties)
  show "SETS_Classical_Properties_axioms lift_full lift_complement lift_union lift_equiv"
    unfolding SETS_Classical_Properties_axioms_def
    by (simp add: lift_equiv_def lift_union_def lift_complement_def lift_full_def
        Sets_union_complement_self)
qed


interpretation lift_SETS_Classical_Properties: SETS_Classical_Properties "lift_full" "lift_empty" "lift_prop_inj" "lift_complement" "lift_intersect" "lift_union" "lift_indexed_intersect" "lift_indexed_union" "lift_equiv" "lift_included" "LQaux" "LPaux" "Lconj" "Limply" "Lforall" "Lexists" "Linj" "Lderives"
  by (rule lift_SETS_Classical_Properties)





end

lemma Sets_complement_self_union:
  "equiv (union (complement x) x) full"
  by (rule Sets_equiv_trans[OF Sets_union_comm Sets_union_complement_self])

lemma Sets_contrapositive_CC:
  assumes h: "included (complement y) (complement x)"
  shows "included x y"
proof -
  have x_to_full: "included x (intersect x full)"
    by (rule Sets_included_intersect[OF Sets_included_refl Sets_included_full])
  have full_to_union: "included full (union y (complement y))"
    using Sets_union_complement_self[of y]
    by (simp add: Sets_equiv_Sets_included)
  have lift_union:
    "included (intersect x full) (intersect x (union y (complement y)))"
    by (rule Sets_intersect_mono[proper_rule, OF Sets_included_refl full_to_union])
  have distributed:
    "equiv (intersect x (union y (complement y)))
      (union (intersect x y) (intersect x (complement y)))"
    by (rule Sets_intersect_union_distr_l)
  have to_distributed:
    "included (intersect x (union y (complement y)))
      (union (intersect x y) (intersect x (complement y)))"
    using distributed by (simp add: Sets_equiv_Sets_included)
  have first: "included (intersect x y) y" by (rule Sets_intersect_included2)
  have second_mono:
    "included (intersect x (complement y)) (intersect x (complement x))"
    by (rule Sets_intersect_mono[proper_rule, OF Sets_included_refl h])
  have second_empty: "included (intersect x (complement x)) empty"
    using Sets_intersect_complement_self
    by (simp add: Sets_equiv_Sets_included)
  have second: "included (intersect x (complement y)) y"
    by (rule Sets_included_trans[OF second_mono
          Sets_included_trans[OF second_empty Sets_empty_included]])
  have branches:
    "included (union (intersect x y) (intersect x (complement y))) y"
    by (rule Sets_union_included[OF first second])
  show ?thesis
    by (rule Sets_included_trans[OF x_to_full
          Sets_included_trans[OF lift_union
            Sets_included_trans[OF to_distributed branches]]])
qed

lemma Sets_contrapositive_CP:
  assumes h: "included (complement x) y"
  shows "included (complement y) x"
proof (rule Sets_contrapositive_CC)
  have y_double: "included y (complement (complement y))"
    by (rule Sets_included_double_complement)
  show "included (complement x) (complement (complement y))"
    by (rule Sets_included_trans[OF h y_double])
qed

lemma Sets_complement_complement:
  "equiv (complement (complement x)) x"
proof (simp add: Sets_equiv_Sets_included; intro conjI)
  show "included (complement (complement x)) x"
    by (rule Sets_contrapositive_CP[OF Sets_included_refl])
  show "included x (complement (complement x))"
    by (rule Sets_included_double_complement)
qed

lemma Sets_complement_intersect:
  "equiv (complement (intersect x y))
    (union (complement x) (complement y))"
proof (simp add: Sets_equiv_Sets_included; intro conjI)
  show "included (complement (intersect x y))
      (union (complement x) (complement y))"
  proof (rule Sets_contrapositive_CC)
    have de_morgan:
      "equiv (complement (union (complement x) (complement y)))
        (intersect (complement (complement x)) (complement (complement y)))"
      by (rule Sets_complement_union)
    have cancel:
      "equiv (intersect (complement (complement x)) (complement (complement y)))
        (intersect x y)"
      by (rule Sets_intersect_congr[proper_rule]; rule Sets_complement_complement)
    have left_eq:
      "equiv (complement (union (complement x) (complement y))) (intersect x y)"
      by (rule Sets_equiv_trans[OF de_morgan cancel])
    have base: "included (intersect x y) (complement (complement (intersect x y)))"
      by (rule Sets_included_double_complement)
    show "included (complement (union (complement x) (complement y)))
      (complement (complement (intersect x y)))"
      by (rule iffD2[OF Sets_included_congr[proper_rule, OF left_eq Sets_equiv_refl] base])
  qed
  show "included (union (complement x) (complement y))
      (complement (intersect x y))"
    by (rule Sets_included_complement_intersect)
qed

end

end
