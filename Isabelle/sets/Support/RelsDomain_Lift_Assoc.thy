theory RelsDomain_Lift_Assoc
  imports "./RelsDomain_Bridge_Base"
begin

locale lift_assoc_sets_core =
  fixes prop_inj :: "bool \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes Sets_included_refl: "included x x"
    and Sets_included_trans:
      "included x y \<Longrightarrow> included y z \<Longrightarrow> included x z"
    and Sets_equiv_Sets_included:
      "equiv x y \<longleftrightarrow> (included x y \<and> included y x)"
    and Sets_included_intersect:
      "included x y \<Longrightarrow> included x z \<Longrightarrow>
        included x (intersect y z)"
    and Sets_prop_inj_included:
      "(P \<Longrightarrow> included x y) \<Longrightarrow>
        included (intersect (prop_inj P) x) y"
    and Sets_included_prop_inj: "P \<Longrightarrow> included x (prop_inj P)"
    and Sets_included_indexed_union: "included (F i) (indexed_union F)"
    and Sets_indexed_union_included:
      "(\<And>i. included (F i) y) \<Longrightarrow> included (indexed_union F) y"

locale bridge_lift_PRE_RELS_Assoc_Context =
  T: lift_assoc_sets_core prop123 intersect123 indexed_union123_1
    equiv123 included123
  for prop123 :: "bool \<Rightarrow> 'x123"
    and intersect123 :: "'x123 \<Rightarrow> 'x123 \<Rightarrow> 'x123"
    and equiv123 :: "'x123 \<Rightarrow> 'x123 \<Rightarrow> bool"
    and included123 :: "'x123 \<Rightarrow> 'x123 \<Rightarrow> bool"
    and prop12 :: "bool \<Rightarrow> 'x12"
    and intersect12 :: "'x12 \<Rightarrow> 'x12 \<Rightarrow> 'x12"
    and prop23 :: "bool \<Rightarrow> 'x23"
    and intersect23 :: "'x23 \<Rightarrow> 'x23 \<Rightarrow> 'x23"
    and indexed_union12_1 :: "('i1 \<Rightarrow> 'x12) \<Rightarrow> 'x12"
    and indexed_union12_2 :: "('i2 \<Rightarrow> 'x12) \<Rightarrow> 'x12"
    and indexed_union23_2 :: "('i2 \<Rightarrow> 'x23) \<Rightarrow> 'x23"
    and indexed_union23_3 :: "('i3 \<Rightarrow> 'x23) \<Rightarrow> 'x23"
    and indexed_union123_1 :: "('i1 \<Rightarrow> 'x123) \<Rightarrow> 'x123"
    and indexed_union123_2 :: "('i2 \<Rightarrow> 'x123) \<Rightarrow> 'x123"
    and indexed_union123_3 :: "('i3 \<Rightarrow> 'x123) \<Rightarrow> 'x123"
    and indexed_union123_12 :: "('i12 \<Rightarrow> 'x123) \<Rightarrow> 'x123"
    and indexed_union123_23 :: "('i23 \<Rightarrow> 'x123) \<Rightarrow> 'x123"
    and concat12 :: "'x1 \<Rightarrow> 'x2 \<Rightarrow> 'a12 \<Rightarrow> 'x12"
    and concat12_3 :: "'x12 \<Rightarrow> 'x3 \<Rightarrow> 'a23 \<Rightarrow> 'x123"
    and concat23 :: "'x2 \<Rightarrow> 'x3 \<Rightarrow> 'a23 \<Rightarrow> 'x23"
    and concat1_23 :: "'x1 \<Rightarrow> 'x23 \<Rightarrow> 'a12 \<Rightarrow> 'x123"
    and app12 :: "'i1 \<Rightarrow> 'i2 \<Rightarrow> 'i12"
    and app23 :: "'i2 \<Rightarrow> 'i3 \<Rightarrow> 'i23"
    and app12_3 :: "'i12 \<Rightarrow> 'i3 \<Rightarrow> 'i123"
    and app1_23 :: "'i1 \<Rightarrow> 'i23 \<Rightarrow> 'i123" +
  assumes indexed_union123_2_intro:
      "\<And>F i. included123 (F i) (indexed_union123_2 F)"
    and indexed_union123_2_elim:
      "\<And>F y. (\<And>i. included123 (F i) y) \<Longrightarrow> included123 (indexed_union123_2 F) y"
    and indexed_union123_3_intro:
      "\<And>F i. included123 (F i) (indexed_union123_3 F)"
    and indexed_union123_3_elim:
      "\<And>F y. (\<And>i. included123 (F i) y) \<Longrightarrow> included123 (indexed_union123_3 F) y"
    and indexed_union123_12_intro:
      "\<And>F i. included123 (F i) (indexed_union123_12 F)"
    and indexed_union123_12_elim:
      "\<And>F y. (\<And>i. included123 (F i) y) \<Longrightarrow> included123 (indexed_union123_12 F) y"
    and indexed_union123_23_intro:
      "\<And>F i. included123 (F i) (indexed_union123_23 F)"
    and indexed_union123_23_elim:
      "\<And>F y. (\<And>i. included123 (F i) y) \<Longrightarrow> included123 (indexed_union123_23 F) y"
    and concat12_3_union2:
      "\<And>F z a. equiv123 (concat12_3 (indexed_union12_2 F) z a)
        (indexed_union123_2 (\<lambda>i. concat12_3 (F i) z a))"
    and concat12_3_union1:
      "\<And>F z a. equiv123 (concat12_3 (indexed_union12_1 F) z a)
        (indexed_union123_1 (\<lambda>i. concat12_3 (F i) z a))"
    and concat12_3_prop:
      "\<And>P x z a. equiv123
        (concat12_3 (intersect12 (prop12 P) x) z a)
        (intersect123 (prop123 P) (concat12_3 x z a))"
    and concat1_23_union3:
      "\<And>x F a. equiv123 (concat1_23 x (indexed_union23_3 F) a)
        (indexed_union123_3 (\<lambda>i. concat1_23 x (F i) a))"
    and concat1_23_union2:
      "\<And>x F a. equiv123 (concat1_23 x (indexed_union23_2 F) a)
        (indexed_union123_2 (\<lambda>i. concat1_23 x (F i) a))"
    and concat1_23_prop:
      "\<And>P x y a. equiv123
        (concat1_23 x (intersect23 (prop23 P) y) a)
        (intersect123 (prop123 P) (concat1_23 x y a))"
    and base_concat_assoc:
      "\<And>x y z a12 a23. equiv123
        (concat12_3 (concat12 x y a12) z a23)
        (concat1_23 x (concat23 y z a23) a12)"
    and accum_assoc:
      "\<And>i1 i2 i3. app12_3 (app12 i1 i2) i3 = app1_23 i1 (app23 i2 i3)"
begin

abbreviation indexed_lift_concat where
  "indexed_lift_concat outer inner meet pinj combine rel X Y a i \<equiv>
    outer (\<lambda>i2. inner (\<lambda>i1.
      meet (pinj (combine i1 i2 = i)) (rel (X i1) (Y i2) a)))"

definition lift12 where
  "lift12 = indexed_lift_concat indexed_union12_2 indexed_union12_1
    intersect12 prop12 app12 concat12"

definition lift23 where
  "lift23 = indexed_lift_concat indexed_union23_3 indexed_union23_2
    intersect23 prop23 app23 concat23"

definition lift12_3 where
  "lift12_3 = indexed_lift_concat indexed_union123_3 indexed_union123_12
    intersect123 prop123 app12_3 concat12_3"

definition lift1_23 where
  "lift1_23 = indexed_lift_concat indexed_union123_23 indexed_union123_1
    intersect123 prop123 app1_23 concat1_23"

lemma equiv_forward:
  "equiv123 x y \<Longrightarrow> included123 x y"
  using T.Sets_equiv_Sets_included by blast

lemma equiv_backward:
  "equiv123 x y \<Longrightarrow> included123 y x"
  using T.Sets_equiv_Sets_included by blast

lemma concat12_3_lift12_included:
  assumes step: "\<And>i1 i2. app12 i1 i2=i12 \<Longrightarrow>
    included123 (concat12_3 (concat12 (X i1) (Y i2) a12) z a23) target"
  shows "included123 (concat12_3 (lift12 X Y a12 i12) z a23) target"
proof -
  let ?inner1 = "\<lambda>i2 i1. intersect12 (prop12 (app12 i1 i2=i12))
    (concat12 (X i1) (Y i2) a12)"
  let ?inner2 = "\<lambda>i2. indexed_union12_1 (?inner1 i2)"
  have outer_dist: "included123
      (concat12_3 (indexed_union12_2 ?inner2) z a23)
      (indexed_union123_2 (\<lambda>i2. concat12_3 (?inner2 i2) z a23))"
    by (rule equiv_forward[OF concat12_3_union2])
  have union_to_target:
      "included123
        (indexed_union123_2 (\<lambda>i2. concat12_3 (?inner2 i2) z a23)) target"
  proof (rule indexed_union123_2_elim)
    fix i2
    have inner_dist: "included123
        (concat12_3 (indexed_union12_1 (?inner1 i2)) z a23)
        (indexed_union123_1
          (\<lambda>i1. concat12_3 (?inner1 i2 i1) z a23))"
      by (rule equiv_forward[OF concat12_3_union1])
    have inner_to_target:
        "included123
          (indexed_union123_1
            (\<lambda>i1. concat12_3 (?inner1 i2 i1) z a23)) target"
    proof (rule T.Sets_indexed_union_included)
      fix i1
      have guarded: "included123
          (concat12_3 (?inner1 i2 i1) z a23)
          (intersect123 (prop123 (app12 i1 i2=i12))
            (concat12_3 (concat12 (X i1) (Y i2) a12) z a23))"
        by (rule equiv_forward[OF concat12_3_prop])
      have guarded_to_target: "included123
          (intersect123 (prop123 (app12 i1 i2=i12))
            (concat12_3 (concat12 (X i1) (Y i2) a12) z a23)) target"
        by (rule T.Sets_prop_inj_included; rule step)
      show "included123 (concat12_3 (?inner1 i2 i1) z a23) target"
        by (rule T.Sets_included_trans[OF guarded guarded_to_target])
    qed
    show "included123 (concat12_3 (?inner2 i2) z a23) target"
      by (rule T.Sets_included_trans[OF inner_dist inner_to_target])
  qed
  show ?thesis
    unfolding lift12_def
    by (rule T.Sets_included_trans[OF outer_dist union_to_target])
qed

lemma concat1_23_base_into_lift23:
  assumes eq23: "app23 i2 i3=i23"
  shows "included123 (concat1_23 x (concat23 (Y i2) (Z i3) a23) a12)
    (concat1_23 x (lift23 Y Z a23 i23) a12)"
proof -
  let ?base = "concat1_23 x (concat23 (Y i2) (Z i3) a23) a12"
  let ?guarded23 = "intersect23 (prop23 (app23 i2 i3=i23))
    (concat23 (Y i2) (Z i3) a23)"
  have add_guard: "included123 ?base
      (intersect123 (prop123 (app23 i2 i3=i23)) ?base)"
    by (rule T.Sets_included_intersect)
      (rule T.Sets_included_prop_inj[OF eq23], rule T.Sets_included_refl)
  have remove_prop: "included123
      (intersect123 (prop123 (app23 i2 i3=i23)) ?base)
      (concat1_23 x ?guarded23 a12)"
    by (rule equiv_backward[OF concat1_23_prop])
  have into_i2: "included123 (concat1_23 x ?guarded23 a12)
      (indexed_union123_2
        (\<lambda>j. concat1_23 x
          (intersect23 (prop23 (app23 j i3=i23))
            (concat23 (Y j) (Z i3) a23)) a12))"
    by (rule indexed_union123_2_intro[where i=i2])
  have collapse_i2: "included123
      (indexed_union123_2
        (\<lambda>j. concat1_23 x
          (intersect23 (prop23 (app23 j i3=i23))
            (concat23 (Y j) (Z i3) a23)) a12))
      (concat1_23 x
        (indexed_union23_2
          (\<lambda>j. intersect23 (prop23 (app23 j i3=i23))
            (concat23 (Y j) (Z i3) a23))) a12)"
    by (rule equiv_backward[OF concat1_23_union2])
  let ?at_i3 = "indexed_union23_2
    (\<lambda>j. intersect23 (prop23 (app23 j i3=i23))
      (concat23 (Y j) (Z i3) a23))"
  have into_i3: "included123 (concat1_23 x ?at_i3 a12)
      (indexed_union123_3
        (\<lambda>k. concat1_23 x
          (indexed_union23_2
            (\<lambda>j. intersect23 (prop23 (app23 j k=i23))
              (concat23 (Y j) (Z k) a23))) a12))"
    by (rule indexed_union123_3_intro[where i=i3])
  have collapse_i3: "included123
      (indexed_union123_3
        (\<lambda>k. concat1_23 x
          (indexed_union23_2
            (\<lambda>j. intersect23 (prop23 (app23 j k=i23))
              (concat23 (Y j) (Z k) a23))) a12))
      (concat1_23 x
        (indexed_union23_3
          (\<lambda>k. indexed_union23_2
            (\<lambda>j. intersect23 (prop23 (app23 j k=i23))
              (concat23 (Y j) (Z k) a23)))) a12)"
    by (rule equiv_backward[OF concat1_23_union3])
  show ?thesis
    unfolding lift23_def
    by (rule T.Sets_included_trans[OF add_guard],
      rule T.Sets_included_trans[OF remove_prop],
      rule T.Sets_included_trans[OF into_i2],
      rule T.Sets_included_trans[OF collapse_i2],
      rule T.Sets_included_trans[OF into_i3 collapse_i3])
qed

lemma lift_PRE_RELS_Assoc_forward:
  "included123
    (lift12_3 (lift12 X Y a12) Z a23 i)
    (lift1_23 X (lift23 Y Z a23) a12 i)"
proof -
  let ?rhs = "lift1_23 X (lift23 Y Z a23) a12 i"
  show ?thesis
    unfolding lift12_3_def
  proof (rule indexed_union123_3_elim)
    fix i3
    show "included123
      (indexed_union123_12
        (\<lambda>i12. intersect123 (prop123 (app12_3 i12 i3=i))
          (concat12_3 (lift12 X Y a12 i12) (Z i3) a23))) ?rhs"
    proof (rule indexed_union123_12_elim)
      fix i12
      show "included123
        (intersect123 (prop123 (app12_3 i12 i3=i))
          (concat12_3 (lift12 X Y a12 i12) (Z i3) a23)) ?rhs"
      proof (rule T.Sets_prop_inj_included)
        assume outer_eq: "app12_3 i12 i3=i"
        show "included123 (concat12_3 (lift12 X Y a12 i12) (Z i3) a23) ?rhs"
        proof (rule concat12_3_lift12_included)
          fix i1 i2
          assume inner_eq: "app12 i1 i2=i12"
          have assoc_to: "included123
              (concat12_3 (concat12 (X i1) (Y i2) a12) (Z i3) a23)
              (concat1_23 (X i1) (concat23 (Y i2) (Z i3) a23) a12)"
            by (rule equiv_forward[OF base_concat_assoc])
          have into_lift23: "included123
              (concat1_23 (X i1) (concat23 (Y i2) (Z i3) a23) a12)
              (concat1_23 (X i1)
                (lift23 Y Z a23 (app23 i2 i3)) a12)"
            by (rule concat1_23_base_into_lift23; rule refl)
          have core: "included123
              (concat12_3 (concat12 (X i1) (Y i2) a12) (Z i3) a23)
              (concat1_23 (X i1)
                (lift23 Y Z a23 (app23 i2 i3)) a12)"
            by (rule T.Sets_included_trans[OF assoc_to into_lift23])
          have rhs_eq: "app1_23 i1 (app23 i2 i3)=i"
            using accum_assoc[of i1 i2 i3] inner_eq outer_eq by simp
          have guarded: "included123
              (concat1_23 (X i1) (lift23 Y Z a23 (app23 i2 i3)) a12)
              (intersect123 (prop123 (app1_23 i1 (app23 i2 i3)=i))
                (concat1_23 (X i1)
                  (lift23 Y Z a23 (app23 i2 i3)) a12))"
            by (rule T.Sets_included_intersect)
              (rule T.Sets_included_prop_inj[OF rhs_eq], rule T.Sets_included_refl)
          have into_i1: "included123
              (intersect123 (prop123 (app1_23 i1 (app23 i2 i3)=i))
                (concat1_23 (X i1)
                  (lift23 Y Z a23 (app23 i2 i3)) a12))
              (indexed_union123_1
                (\<lambda>j. intersect123 (prop123 (app1_23 j (app23 i2 i3)=i))
                  (concat1_23 (X j)
                    (lift23 Y Z a23 (app23 i2 i3)) a12)))"
            by (rule T.Sets_included_indexed_union[where i=i1])
          have into_i23: "included123
              (indexed_union123_1
                (\<lambda>j. intersect123 (prop123 (app1_23 j (app23 i2 i3)=i))
                  (concat1_23 (X j)
                    (lift23 Y Z a23 (app23 i2 i3)) a12))) ?rhs"
            unfolding lift1_23_def
            by (rule indexed_union123_23_intro[where i="app23 i2 i3"])
          show "included123
              (concat12_3 (concat12 (X i1) (Y i2) a12) (Z i3) a23) ?rhs"
            by (rule T.Sets_included_trans[OF core],
              rule T.Sets_included_trans[OF guarded],
              rule T.Sets_included_trans[OF into_i1 into_i23])
        qed
      qed
    qed
  qed
qed

lemma concat1_23_lift23_included:
  assumes step: "\<And>i2 i3. app23 i2 i3=i23 \<Longrightarrow>
    included123 (concat1_23 x (concat23 (Y i2) (Z i3) a23) a12) target"
  shows "included123 (concat1_23 x (lift23 Y Z a23 i23) a12) target"
proof -
  let ?inner2 = "\<lambda>i3 i2. intersect23 (prop23 (app23 i2 i3=i23))
    (concat23 (Y i2) (Z i3) a23)"
  let ?inner3 = "\<lambda>i3. indexed_union23_2 (?inner2 i3)"
  have outer_dist: "included123
      (concat1_23 x (indexed_union23_3 ?inner3) a12)
      (indexed_union123_3 (\<lambda>i3. concat1_23 x (?inner3 i3) a12))"
    by (rule equiv_forward[OF concat1_23_union3])
  have union_to_target:
      "included123
        (indexed_union123_3 (\<lambda>i3. concat1_23 x (?inner3 i3) a12)) target"
  proof (rule indexed_union123_3_elim)
    fix i3
    have inner_dist: "included123
        (concat1_23 x (indexed_union23_2 (?inner2 i3)) a12)
        (indexed_union123_2
          (\<lambda>i2. concat1_23 x (?inner2 i3 i2) a12))"
      by (rule equiv_forward[OF concat1_23_union2])
    have inner_to_target:
        "included123
          (indexed_union123_2
            (\<lambda>i2. concat1_23 x (?inner2 i3 i2) a12)) target"
    proof (rule indexed_union123_2_elim)
      fix i2
      have guarded: "included123
          (concat1_23 x (?inner2 i3 i2) a12)
          (intersect123 (prop123 (app23 i2 i3=i23))
            (concat1_23 x (concat23 (Y i2) (Z i3) a23) a12))"
        by (rule equiv_forward[OF concat1_23_prop])
      have guarded_to_target: "included123
          (intersect123 (prop123 (app23 i2 i3=i23))
            (concat1_23 x (concat23 (Y i2) (Z i3) a23) a12)) target"
        by (rule T.Sets_prop_inj_included; rule step)
      show "included123 (concat1_23 x (?inner2 i3 i2) a12) target"
        by (rule T.Sets_included_trans[OF guarded guarded_to_target])
    qed
    show "included123 (concat1_23 x (?inner3 i3) a12) target"
      by (rule T.Sets_included_trans[OF inner_dist inner_to_target])
  qed
  show ?thesis
    unfolding lift23_def
    by (rule T.Sets_included_trans[OF outer_dist union_to_target])
qed

lemma concat12_3_base_into_lift12:
  assumes eq12: "app12 i1 i2=i12"
  shows "included123 (concat12_3 (concat12 (X i1) (Y i2) a12) z a23)
    (concat12_3 (lift12 X Y a12 i12) z a23)"
proof -
  let ?base = "concat12_3 (concat12 (X i1) (Y i2) a12) z a23"
  let ?guarded12 = "intersect12 (prop12 (app12 i1 i2=i12))
    (concat12 (X i1) (Y i2) a12)"
  have add_guard: "included123 ?base
      (intersect123 (prop123 (app12 i1 i2=i12)) ?base)"
    by (rule T.Sets_included_intersect)
      (rule T.Sets_included_prop_inj[OF eq12], rule T.Sets_included_refl)
  have remove_prop: "included123
      (intersect123 (prop123 (app12 i1 i2=i12)) ?base)
      (concat12_3 ?guarded12 z a23)"
    by (rule equiv_backward[OF concat12_3_prop])
  have into_i1: "included123 (concat12_3 ?guarded12 z a23)
      (indexed_union123_1
        (\<lambda>j. concat12_3
          (intersect12 (prop12 (app12 j i2=i12))
            (concat12 (X j) (Y i2) a12)) z a23))"
    by (rule T.Sets_included_indexed_union[where i=i1])
  have collapse_i1: "included123
      (indexed_union123_1
        (\<lambda>j. concat12_3
          (intersect12 (prop12 (app12 j i2=i12))
            (concat12 (X j) (Y i2) a12)) z a23))
      (concat12_3
        (indexed_union12_1
          (\<lambda>j. intersect12 (prop12 (app12 j i2=i12))
            (concat12 (X j) (Y i2) a12))) z a23)"
    by (rule equiv_backward[OF concat12_3_union1])
  let ?at_i2 = "indexed_union12_1
    (\<lambda>j. intersect12 (prop12 (app12 j i2=i12))
      (concat12 (X j) (Y i2) a12))"
  have into_i2: "included123 (concat12_3 ?at_i2 z a23)
      (indexed_union123_2
        (\<lambda>k. concat12_3
          (indexed_union12_1
            (\<lambda>j. intersect12 (prop12 (app12 j k=i12))
              (concat12 (X j) (Y k) a12))) z a23))"
    by (rule indexed_union123_2_intro[where i=i2])
  have collapse_i2: "included123
      (indexed_union123_2
        (\<lambda>k. concat12_3
          (indexed_union12_1
            (\<lambda>j. intersect12 (prop12 (app12 j k=i12))
              (concat12 (X j) (Y k) a12))) z a23))
      (concat12_3
        (indexed_union12_2
          (\<lambda>k. indexed_union12_1
            (\<lambda>j. intersect12 (prop12 (app12 j k=i12))
              (concat12 (X j) (Y k) a12)))) z a23)"
    by (rule equiv_backward[OF concat12_3_union2])
  show ?thesis
    unfolding lift12_def
    by (rule T.Sets_included_trans[OF add_guard],
      rule T.Sets_included_trans[OF remove_prop],
      rule T.Sets_included_trans[OF into_i1],
      rule T.Sets_included_trans[OF collapse_i1],
      rule T.Sets_included_trans[OF into_i2 collapse_i2])
qed

lemma lift_PRE_RELS_Assoc_backward:
  "included123
    (lift1_23 X (lift23 Y Z a23) a12 i)
    (lift12_3 (lift12 X Y a12) Z a23 i)"
proof -
  let ?lhs = "lift12_3 (lift12 X Y a12) Z a23 i"
  show ?thesis
    unfolding lift1_23_def
  proof (rule indexed_union123_23_elim)
    fix i23
    show "included123
      (indexed_union123_1
        (\<lambda>i1. intersect123 (prop123 (app1_23 i1 i23=i))
          (concat1_23 (X i1) (lift23 Y Z a23 i23) a12))) ?lhs"
    proof (rule T.Sets_indexed_union_included)
      fix i1
      show "included123
        (intersect123 (prop123 (app1_23 i1 i23=i))
          (concat1_23 (X i1) (lift23 Y Z a23 i23) a12)) ?lhs"
      proof (rule T.Sets_prop_inj_included)
        assume outer_eq: "app1_23 i1 i23=i"
        show "included123 (concat1_23 (X i1) (lift23 Y Z a23 i23) a12) ?lhs"
        proof (rule concat1_23_lift23_included)
          fix i2 i3
          assume inner_eq: "app23 i2 i3=i23"
          have assoc_to: "included123
              (concat1_23 (X i1) (concat23 (Y i2) (Z i3) a23) a12)
              (concat12_3 (concat12 (X i1) (Y i2) a12) (Z i3) a23)"
            by (rule equiv_backward[OF base_concat_assoc])
          have into_lift12: "included123
              (concat12_3 (concat12 (X i1) (Y i2) a12) (Z i3) a23)
              (concat12_3 (lift12 X Y a12 (app12 i1 i2)) (Z i3) a23)"
            by (rule concat12_3_base_into_lift12; rule refl)
          have core: "included123
              (concat1_23 (X i1) (concat23 (Y i2) (Z i3) a23) a12)
              (concat12_3 (lift12 X Y a12 (app12 i1 i2)) (Z i3) a23)"
            by (rule T.Sets_included_trans[OF assoc_to into_lift12])
          have lhs_eq: "app12_3 (app12 i1 i2) i3=i"
            using accum_assoc[of i1 i2 i3] inner_eq outer_eq by simp
          have guarded: "included123
              (concat12_3 (lift12 X Y a12 (app12 i1 i2)) (Z i3) a23)
              (intersect123 (prop123 (app12_3 (app12 i1 i2) i3=i))
                (concat12_3 (lift12 X Y a12 (app12 i1 i2)) (Z i3) a23))"
            by (rule T.Sets_included_intersect)
              (rule T.Sets_included_prop_inj[OF lhs_eq], rule T.Sets_included_refl)
          have into_i12: "included123
              (intersect123 (prop123 (app12_3 (app12 i1 i2) i3=i))
                (concat12_3 (lift12 X Y a12 (app12 i1 i2)) (Z i3) a23))
              (indexed_union123_12
                (\<lambda>j. intersect123 (prop123 (app12_3 j i3=i))
                  (concat12_3 (lift12 X Y a12 j) (Z i3) a23)))"
            by (rule indexed_union123_12_intro[where i="app12 i1 i2"])
          have into_i3: "included123
              (indexed_union123_12
                (\<lambda>j. intersect123 (prop123 (app12_3 j i3=i))
                  (concat12_3 (lift12 X Y a12 j) (Z i3) a23))) ?lhs"
            unfolding lift12_3_def
            by (rule indexed_union123_3_intro[where i=i3])
          show "included123
              (concat1_23 (X i1) (concat23 (Y i2) (Z i3) a23) a12) ?lhs"
            by (rule T.Sets_included_trans[OF core],
              rule T.Sets_included_trans[OF guarded],
              rule T.Sets_included_trans[OF into_i12 into_i3])
        qed
      qed
    qed
  qed
qed

lemma bridge_Rels_concat_assoc_aux:
  "Sets.lift_equiv equiv123
    (lift12_3 (lift12 X Y a12) Z a23)
    (lift1_23 X (lift23 Y Z a23) a12)"
  unfolding Sets.lift_equiv_def T.Sets_equiv_Sets_included
  proof (intro allI)
    fix i
    show "included123 (lift12_3 (lift12 X Y a12) Z a23 i)
        (lift1_23 X (lift23 Y Z a23) a12 i) \<and>
      included123 (lift1_23 X (lift23 Y Z a23) a12 i)
        (lift12_3 (lift12 X Y a12) Z a23 i)"
    proof
      show "included123 (lift12_3 (lift12 X Y a12) Z a23 i)
          (lift1_23 X (lift23 Y Z a23) a12 i)"
        by (rule lift_PRE_RELS_Assoc_forward)
      show "included123 (lift1_23 X (lift23 Y Z a23) a12 i)
          (lift12_3 (lift12 X Y a12) Z a23 i)"
        by (rule lift_PRE_RELS_Assoc_backward)
    qed
  qed

text \<open>Compact associativity proof.\<close>

end
text \<open>Generic proof of the lifted relation associativity instance.\<close>

end
