theory RelsDomain_Lift_Properties
  imports "./RelsDomain_Bridge_Base"
begin

locale bridge_lift_PRE_RELS_Properties_Context =
  T: lift_rels_sets_core prop_injT intersectT unionT equivT includedT
    indexed_union1 indexed_union2 +
  P: pre_rels_properties_core concat_aux unionR unionS unionT equivT
    includedR includedS includedT
  for unionR :: "'r \<Rightarrow> 'r \<Rightarrow> 'r"
    and includedR :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and unionS :: "'s \<Rightarrow> 's \<Rightarrow> 's"
    and includedS :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and prop_injT :: "bool \<Rightarrow> 't"
    and intersectT :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and unionT :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equivT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and includedT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and indexed_union1 :: "('i1 \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union2 :: "('i2 \<Rightarrow> 't) \<Rightarrow> 't"
    and concat_aux :: "'r \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 't"
    and app :: "'i1 \<Rightarrow> 'i2 \<Rightarrow> 'i"
    and lifted_concat ::
      "('i1 \<Rightarrow> 'r) \<Rightarrow> ('i2 \<Rightarrow> 's) \<Rightarrow>
       'a \<Rightarrow> 'i \<Rightarrow> 't" +
  assumes lifted_concat_def:
    "lifted_concat X Y a i = indexed_union2 (\<lambda>i2. indexed_union1 (\<lambda>i1.
      intersectT (prop_injT (app i1 i2 = i))
        (concat_aux (X i1) (Y i2) a)))"
begin

lemma indexed_union_union_distrib:
  fixes U :: "('j \<Rightarrow> 't) \<Rightarrow> 't"
    and F G H :: "'j \<Rightarrow> 't"
  assumes intro: "\<And>K j. includedT (K j) (U K)"
    and elim: "\<And>K y. (\<And>j. includedT (K j) y) \<Longrightarrow> includedT (U K) y"
    and point: "\<And>j. equivT (F j) (unionT (G j) (H j))"
  shows "equivT (U F) (unionT (U G) (U H))"
  unfolding T.Sets_equiv_Sets_included
proof
  show "includedT (U F) (unionT (U G) (U H))"
  proof (rule elim)
    fix j
    have one: "includedT (F j) (unionT (G j) (H j))"
      using point[of j] T.Sets_equiv_Sets_included by blast
    have two: "includedT (unionT (G j) (H j)) (unionT (U G) (U H))"
      by (rule T.Sets_union_mono; rule intro)
    show "includedT (F j) (unionT (U G) (U H))"
      by (rule T.Sets_included_trans[OF one two])
  qed
  show "includedT (unionT (U G) (U H)) (U F)"
  proof (rule T.Sets_union_included)
    show "includedT (U G) (U F)"
    proof (rule elim)
      fix j
      have one: "includedT (G j) (unionT (G j) (H j))"
        by (rule T.Sets_included_union1)
      have two: "includedT (unionT (G j) (H j)) (F j)"
        using point[of j] T.Sets_equiv_Sets_included by blast
      have three: "includedT (F j) (U F)" by (rule intro)
      show "includedT (G j) (U F)"
        by (rule T.Sets_included_trans[OF one],
            rule T.Sets_included_trans[OF two three])
    qed
    show "includedT (U H) (U F)"
    proof (rule elim)
      fix j
      have one: "includedT (H j) (unionT (G j) (H j))"
        by (rule T.Sets_included_union2)
      have two: "includedT (unionT (G j) (H j)) (F j)"
        using point[of j] T.Sets_equiv_Sets_included by blast
      have three: "includedT (F j) (U F)" by (rule intro)
      show "includedT (H j) (U F)"
        by (rule T.Sets_included_trans[OF one],
            rule T.Sets_included_trans[OF two three])
    qed
  qed
qed

lemma lifted_concat_union_right:
  "Sets.lift_equiv equivT
    (lifted_concat (Sets.lift_union unionR X1 X2) Y a)
    (Sets.lift_union unionT (lifted_concat X1 Y a) (lifted_concat X2 Y a))"
  unfolding Sets.lift_equiv_def Sets.lift_union_def lifted_concat_def
proof
  fix i
  let ?F = "\<lambda>i2 i1. intersectT (prop_injT (app i1 i2=i))
    (concat_aux (unionR (X1 i1) (X2 i1)) (Y i2) a)"
  let ?G = "\<lambda>i2 i1. intersectT (prop_injT (app i1 i2=i))
    (concat_aux (X1 i1) (Y i2) a)"
  let ?H = "\<lambda>i2 i1. intersectT (prop_injT (app i1 i2=i))
    (concat_aux (X2 i1) (Y i2) a)"
  have inner: "\<And>i2. equivT (indexed_union1 (?F i2))
      (unionT (indexed_union1 (?G i2)) (indexed_union1 (?H i2)))"
  proof -
    fix i2
    show "equivT (indexed_union1 (?F i2))
        (unionT (indexed_union1 (?G i2)) (indexed_union1 (?H i2)))"
    proof (rule indexed_union_union_distrib[OF
          T.Sets_included_indexed_union1 T.Sets_indexed_union1_included])
      fix i1
      have base: "equivT (concat_aux (unionR (X1 i1) (X2 i1)) (Y i2) a)
          (unionT (concat_aux (X1 i1) (Y i2) a)
            (concat_aux (X2 i1) (Y i2) a))"
        by (rule P.Rels_concat_union_distr_r_aux)
      have step: "equivT (?F i2 i1)
          (intersectT (prop_injT (app i1 i2=i))
            (unionT (concat_aux (X1 i1) (Y i2) a)
              (concat_aux (X2 i1) (Y i2) a)))"
        by (rule T.Sets_intersect_congr[OF T.Sets_equiv_refl base])
      show "equivT (?F i2 i1) (unionT (?G i2 i1) (?H i2 i1))"
        by (rule T.Sets_equiv_trans[OF step T.Sets_intersect_union_distr_l])
    qed
  qed
  show "equivT (indexed_union2 (\<lambda>i2. indexed_union1 (?F i2)))
      (unionT (indexed_union2 (\<lambda>i2. indexed_union1 (?G i2)))
        (indexed_union2 (\<lambda>i2. indexed_union1 (?H i2))))"
    by (rule indexed_union_union_distrib[OF
          T.Sets_included_indexed_union2 T.Sets_indexed_union2_included inner])
qed

lemma lifted_concat_union_left:
  "Sets.lift_equiv equivT
    (lifted_concat X (Sets.lift_union unionS Y1 Y2) a)
    (Sets.lift_union unionT (lifted_concat X Y1 a) (lifted_concat X Y2 a))"
  unfolding Sets.lift_equiv_def Sets.lift_union_def lifted_concat_def
proof
  fix i
  let ?F = "\<lambda>i2 i1. intersectT (prop_injT (app i1 i2=i))
    (concat_aux (X i1) (unionS (Y1 i2) (Y2 i2)) a)"
  let ?G = "\<lambda>i2 i1. intersectT (prop_injT (app i1 i2=i))
    (concat_aux (X i1) (Y1 i2) a)"
  let ?H = "\<lambda>i2 i1. intersectT (prop_injT (app i1 i2=i))
    (concat_aux (X i1) (Y2 i2) a)"
  have inner: "\<And>i2. equivT (indexed_union1 (?F i2))
      (unionT (indexed_union1 (?G i2)) (indexed_union1 (?H i2)))"
  proof -
    fix i2
    show "equivT (indexed_union1 (?F i2))
        (unionT (indexed_union1 (?G i2)) (indexed_union1 (?H i2)))"
    proof (rule indexed_union_union_distrib[OF
          T.Sets_included_indexed_union1 T.Sets_indexed_union1_included])
      fix i1
      have base: "equivT (concat_aux (X i1) (unionS (Y1 i2) (Y2 i2)) a)
          (unionT (concat_aux (X i1) (Y1 i2) a)
            (concat_aux (X i1) (Y2 i2) a))"
        by (rule P.Rels_concat_union_distr_l_aux)
      have step: "equivT (?F i2 i1)
          (intersectT (prop_injT (app i1 i2=i))
            (unionT (concat_aux (X i1) (Y1 i2) a)
              (concat_aux (X i1) (Y2 i2) a)))"
        by (rule T.Sets_intersect_congr[OF T.Sets_equiv_refl base])
      show "equivT (?F i2 i1) (unionT (?G i2 i1) (?H i2 i1))"
        by (rule T.Sets_equiv_trans[OF step T.Sets_intersect_union_distr_l])
    qed
  qed
  show "equivT (indexed_union2 (\<lambda>i2. indexed_union1 (?F i2)))
      (unionT (indexed_union2 (\<lambda>i2. indexed_union1 (?G i2)))
        (indexed_union2 (\<lambda>i2. indexed_union1 (?H i2))))"
    by (rule indexed_union_union_distrib[OF
          T.Sets_included_indexed_union2 T.Sets_indexed_union2_included inner])
qed

lemma lifted_concat_mono:
  assumes XX: "Sets.lift_included includedR X X'"
    and YY: "Sets.lift_included includedS Y Y'"
  shows "Sets.lift_included includedT (lifted_concat X Y a) (lifted_concat X' Y' a)"
  unfolding Sets.lift_included_def lifted_concat_def
proof
  fix i
  show "includedT
      (indexed_union2 (\<lambda>i2. indexed_union1 (\<lambda>i1.
        intersectT (prop_injT (app i1 i2=i)) (concat_aux (X i1) (Y i2) a))))
      (indexed_union2 (\<lambda>i2. indexed_union1 (\<lambda>i1.
        intersectT (prop_injT (app i1 i2=i)) (concat_aux (X' i1) (Y' i2) a))))"
  proof (rule T.Sets_indexed_union2_mono, rule T.Sets_indexed_union1_mono)
    fix i1 i2
    show "includedT
      (intersectT (prop_injT (app i1 i2=i)) (concat_aux (X i1) (Y i2) a))
      (intersectT (prop_injT (app i1 i2=i)) (concat_aux (X' i1) (Y' i2) a))"
      by (rule T.Sets_intersect_mono[OF T.Sets_included_refl],
          rule P.Rels_concat_mono_aux;
          use XX YY in \<open>auto simp: Sets.lift_included_def\<close>)
  qed
qed

lemmas bridge_Rels_concat_union_distr_r_aux =
  lifted_concat_union_right
lemmas bridge_Rels_concat_union_distr_l_aux =
  lifted_concat_union_left
lemmas bridge_Rels_concat_mono_aux =
  lifted_concat_mono

end

end
