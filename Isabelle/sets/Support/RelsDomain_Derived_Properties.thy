theory RelsDomain_Derived_Properties
  imports "./RelsDomain_Bridge_Base"
begin

locale bridge_Deriveds_RELS_Properties_Context =
  T: derived_rels_sets_core unionT indexed_unionT equivT includedT +
  P: pre_rels_properties_core concat_aux unionR unionS unionT equivT
    includedR includedS includedT
  for unionR :: "'r \<Rightarrow> 'r \<Rightarrow> 'r"
    and includedR :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and unionS :: "'s \<Rightarrow> 's \<Rightarrow> 's"
    and includedS :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and unionT :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_unionT :: "('a \<Rightarrow> 't) \<Rightarrow> 't"
    and equivT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and includedT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and concat_aux :: "'r \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 't"
    and derived_concat :: "('b \<Rightarrow> 'r) \<Rightarrow> ('a \<Rightarrow> 's) \<Rightarrow> 'b \<Rightarrow> 't" +
  assumes derived_concat_def:
    "derived_concat X Y b = indexed_unionT (\<lambda>a. concat_aux (X b) (Y a) a)"
begin

lemma indexed_union_union_distrib:
  fixes F G H :: "'a \<Rightarrow> 't"
  assumes point: "\<And>i. equivT (F i) (unionT (G i) (H i))"
  shows "equivT (indexed_unionT F)
    (unionT (indexed_unionT G) (indexed_unionT H))"
  unfolding T.Sets_equiv_Sets_included
proof
  show "includedT (indexed_unionT F)
      (unionT (indexed_unionT G) (indexed_unionT H))"
  proof (rule T.Sets_indexed_union_included)
    fix i
    have to_union: "includedT (F i) (unionT (G i) (H i))"
      using point[of i] T.Sets_equiv_Sets_included by blast
    have lift: "includedT (unionT (G i) (H i))
        (unionT (indexed_unionT G) (indexed_unionT H))"
      by (rule T.Sets_union_mono; rule T.Sets_included_indexed_union)
    show "includedT (F i)
        (unionT (indexed_unionT G) (indexed_unionT H))"
      by (rule T.Sets_included_trans[OF to_union lift])
  qed
  show "includedT (unionT (indexed_unionT G) (indexed_unionT H))
      (indexed_unionT F)"
  proof (rule T.Sets_union_included)
    show "includedT (indexed_unionT G) (indexed_unionT F)"
    proof (rule T.Sets_indexed_union_mono)
      fix i
      have into: "includedT (G i) (unionT (G i) (H i))"
        by (rule T.Sets_included_union1)
      have reverse_inclusion: "includedT (unionT (G i) (H i)) (F i)"
        using point[of i] T.Sets_equiv_Sets_included by blast
      show "includedT (G i) (F i)"
        by (rule T.Sets_included_trans[OF into reverse_inclusion])
    qed
    show "includedT (indexed_unionT H) (indexed_unionT F)"
    proof (rule T.Sets_indexed_union_mono)
      fix i
      have into: "includedT (H i) (unionT (G i) (H i))"
        by (rule T.Sets_included_union2)
      have reverse_inclusion: "includedT (unionT (G i) (H i)) (F i)"
        using point[of i] T.Sets_equiv_Sets_included by blast
      show "includedT (H i) (F i)"
        by (rule T.Sets_included_trans[OF into reverse_inclusion])
    qed
  qed
qed

lemma bridge_Rels_concat_union_distr_r:
  "Sets.lift_equiv equivT
    (derived_concat (Sets.lift_union unionR x1 x2) y)
    (Sets.lift_union unionT (derived_concat x1 y) (derived_concat x2 y))"
  unfolding Sets.lift_equiv_def Sets.lift_union_def derived_concat_def
  proof
    fix b
    show "equivT
      (indexed_unionT (\<lambda>a. concat_aux (unionR (x1 b) (x2 b)) (y a) a))
      (unionT (indexed_unionT (\<lambda>a. concat_aux (x1 b) (y a) a))
        (indexed_unionT (\<lambda>a. concat_aux (x2 b) (y a) a)))"
      unfolding T.Sets_equiv_Sets_included
    proof
      show "includedT
        (indexed_unionT (\<lambda>a. concat_aux (unionR (x1 b) (x2 b)) (y a) a))
        (unionT (indexed_unionT (\<lambda>a. concat_aux (x1 b) (y a) a))
          (indexed_unionT (\<lambda>a. concat_aux (x2 b) (y a) a)))"
      proof (rule T.Sets_indexed_union_included)
        fix a
        note law = P.Rels_concat_union_distr_r_aux[of "x1 b" "x2 b" "y a" a]
        have to_union: "includedT (concat_aux (unionR (x1 b) (x2 b)) (y a) a)
            (unionT (concat_aux (x1 b) (y a) a) (concat_aux (x2 b) (y a) a))"
          using law T.Sets_equiv_Sets_included by blast
        have lift: "includedT
            (unionT (concat_aux (x1 b) (y a) a) (concat_aux (x2 b) (y a) a))
            (unionT (indexed_unionT (\<lambda>a. concat_aux (x1 b) (y a) a))
              (indexed_unionT (\<lambda>a. concat_aux (x2 b) (y a) a)))"
          by (rule T.Sets_union_mono; rule T.Sets_included_indexed_union)
        show "includedT (concat_aux (unionR (x1 b) (x2 b)) (y a) a)
            (unionT (indexed_unionT (\<lambda>a. concat_aux (x1 b) (y a) a))
              (indexed_unionT (\<lambda>a. concat_aux (x2 b) (y a) a)))"
          by (rule T.Sets_included_trans[OF to_union lift])
      qed
      show "includedT
        (unionT (indexed_unionT (\<lambda>a. concat_aux (x1 b) (y a) a))
          (indexed_unionT (\<lambda>a. concat_aux (x2 b) (y a) a)))
        (indexed_unionT (\<lambda>a. concat_aux (unionR (x1 b) (x2 b)) (y a) a))"
      proof (rule T.Sets_union_included)
        show "includedT (indexed_unionT (\<lambda>a. concat_aux (x1 b) (y a) a))
            (indexed_unionT (\<lambda>a. concat_aux (unionR (x1 b) (x2 b)) (y a) a))"
        proof (rule T.Sets_indexed_union_mono)
          fix a
          note law = P.Rels_concat_union_distr_r_aux[of "x1 b" "x2 b" "y a" a]
          have into: "includedT (concat_aux (x1 b) (y a) a)
              (unionT (concat_aux (x1 b) (y a) a) (concat_aux (x2 b) (y a) a))"
            by (rule T.Sets_included_union1)
          have reverse_inclusion: "includedT
              (unionT (concat_aux (x1 b) (y a) a) (concat_aux (x2 b) (y a) a))
              (concat_aux (unionR (x1 b) (x2 b)) (y a) a)"
            using law T.Sets_equiv_Sets_included by blast
          show "includedT (concat_aux (x1 b) (y a) a)
              (concat_aux (unionR (x1 b) (x2 b)) (y a) a)"
            by (rule T.Sets_included_trans[OF into reverse_inclusion])
        qed
        show "includedT (indexed_unionT (\<lambda>a. concat_aux (x2 b) (y a) a))
            (indexed_unionT (\<lambda>a. concat_aux (unionR (x1 b) (x2 b)) (y a) a))"
        proof (rule T.Sets_indexed_union_mono)
          fix a
          note law = P.Rels_concat_union_distr_r_aux[of "x1 b" "x2 b" "y a" a]
          have into: "includedT (concat_aux (x2 b) (y a) a)
              (unionT (concat_aux (x1 b) (y a) a) (concat_aux (x2 b) (y a) a))"
            by (rule T.Sets_included_union2)
          have reverse_inclusion: "includedT
              (unionT (concat_aux (x1 b) (y a) a) (concat_aux (x2 b) (y a) a))
              (concat_aux (unionR (x1 b) (x2 b)) (y a) a)"
            using law T.Sets_equiv_Sets_included by blast
          show "includedT (concat_aux (x2 b) (y a) a)
              (concat_aux (unionR (x1 b) (x2 b)) (y a) a)"
            by (rule T.Sets_included_trans[OF into reverse_inclusion])
        qed
      qed
    qed
  qed

lemma bridge_Rels_concat_union_distr_l:
  "Sets.lift_equiv equivT
    (derived_concat x (Sets.lift_union unionS y1 y2))
    (Sets.lift_union unionT (derived_concat x y1) (derived_concat x y2))"
  unfolding Sets.lift_equiv_def Sets.lift_union_def derived_concat_def
  by (intro allI; rule indexed_union_union_distrib;
      rule P.Rels_concat_union_distr_l_aux)

lemma bridge_Rels_concat_mono:
  assumes xx: "Sets.lift_included includedR x x'"
    and yy: "Sets.lift_included includedS y y'"
  shows "Sets.lift_included includedT (derived_concat x y) (derived_concat x' y')"
  unfolding Sets.lift_included_def derived_concat_def
  proof
    fix b
    show "includedT (indexed_unionT (\<lambda>a. concat_aux (x b) (y a) a))
        (indexed_unionT (\<lambda>a. concat_aux (x' b) (y' a) a))"
    proof (rule T.Sets_indexed_union_mono)
      fix a
      show "includedT (concat_aux (x b) (y a) a)
          (concat_aux (x' b) (y' a) a)"
        by (rule P.Rels_concat_mono_aux;
            use xx yy in \<open>simp add: Sets.lift_included_def\<close>)
    qed
  qed

end
text \<open>Generic proof of the derived relation property instance.\<close>

end
