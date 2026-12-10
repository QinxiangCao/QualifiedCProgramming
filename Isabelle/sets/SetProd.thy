theory SetProd
  imports "./SetsDomain" "HOL-Eisbach.Eisbach"
begin

unbundle proper_relation_syntax


locale SETS_PROD =
  fixes liftL :: "'t1 \<Rightarrow> 't"
    and liftR :: "'t2 \<Rightarrow> 't"
begin

interpretation lift_SETS_PROD: SETS_PROD
  "\<lambda>F a. liftL (F a)" "\<lambda>y a. liftR y"
  by unfold_locales

end

context SETS
begin

interpretation Prop_SETS_PROD: SETS_PROD prop_inj id
  by unfold_locales

end

locale SETS_PROD_Distr = SETS_PROD liftL liftR
  for liftL :: "'t1 \<Rightarrow> 't" and liftR :: "'t2 \<Rightarrow> 't" +
  fixes intersect1 :: "'t1 \<Rightarrow> 't1 \<Rightarrow> 't1"
    and intersect2 :: "'t2 \<Rightarrow> 't2 \<Rightarrow> 't2"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union1 :: "'t1 \<Rightarrow> 't1 \<Rightarrow> 't1"
    and union2 :: "'t2 \<Rightarrow> 't2 \<Rightarrow> 't2"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and prop_inj1 :: "bool \<Rightarrow> 't1"
    and prop_inj2 :: "bool \<Rightarrow> 't2"
    and prop_inj :: "bool \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included1 :: "'t1 \<Rightarrow> 't1 \<Rightarrow> bool"
    and included2 :: "'t2 \<Rightarrow> 't2 \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes Sets_liftL_intersect:
      "equiv (liftL (intersect1 x1 y1)) (intersect (liftL x1) (liftL y1))"
    and Sets_liftR_intersect:
      "equiv (liftR (intersect2 x2 y2)) (intersect (liftR x2) (liftR y2))"
    and Sets_liftL_union:
      "equiv (liftL (union1 x1 y1)) (union (liftL x1) (liftL y1))"
    and Sets_liftR_union:
      "equiv (liftR (union2 x2 y2)) (union (liftR x2) (liftR y2))"
    and Sets_liftL_prop_inj: "equiv (liftL (prop_inj1 P)) (prop_inj P)"
    and Sets_liftR_prop_inj: "equiv (liftR (prop_inj2 P)) (prop_inj P)"
    and Sets_liftL_mono: "Proper (included1 \<Rightarrow>\<^sub>r included) liftL"
    and Sets_liftR_mono: "Proper (included2 \<Rightarrow>\<^sub>r included) liftR"

locale SETS_PROD_Comp =
  P12: SETS_PROD liftL_12 liftR_12 + P23: SETS_PROD liftL_23 liftR_23 + P1_23: SETS_PROD liftL_1_23 liftR_1_23 + P12_3: SETS_PROD liftL_12_3 liftR_12_3
  for liftL_12 :: "'t1 \<Rightarrow> 't12"
    and liftR_12 :: "'t2 \<Rightarrow> 't12"
    and liftL_23 :: "'t2 \<Rightarrow> 't23"
    and liftR_23 :: "'t3 \<Rightarrow> 't23"
    and liftL_1_23 :: "'t1 \<Rightarrow> 't"
    and liftR_1_23 :: "'t23 \<Rightarrow> 't"
    and liftL_12_3 :: "'t12 \<Rightarrow> 't"
    and liftR_12_3 :: "'t3 \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool" +
  assumes Sets_liftL_liftL:
      "equiv (liftL_1_23 x1) (liftL_12_3 (liftL_12 x1))"
    and Sets_liftL_liftR:
      "equiv (liftL_12_3 (liftR_12 x2)) (liftR_1_23 (liftL_23 x2))"
    and Sets_liftR_liftR:
      "equiv (liftR_1_23 (liftR_23 x3)) (liftR_12_3 x3)"

context SETS_PROD_Distr
begin

interpretation lift_SETS_PROD_Distr: SETS_PROD_Distr
  "\<lambda>F a. liftL (F a)" "\<lambda>y a. liftR y"
  "\<lambda>F G a. intersect1 (F a) (G a)" intersect2
  "\<lambda>F G a. intersect (F a) (G a)"
  "\<lambda>F G a. union1 (F a) (G a)" union2
  "\<lambda>F G a. union (F a) (G a)"
  "\<lambda>P a. prop_inj1 P" prop_inj2 "\<lambda>P a. prop_inj P"
  "\<lambda>F G. \<forall>a. equiv (F a) (G a)"
  "\<lambda>F G. \<forall>a. included1 (F a) (G a)" included2
  "\<lambda>F G. \<forall>a. included (F a) (G a)"
proof standard
  show "\<And>x y. (\<forall>a. equiv (liftL (intersect1 (x a) (y a)))
    (intersect (liftL (x a)) (liftL (y a))))"
    by (simp add: Sets_liftL_intersect)
  show "\<And>x y. (\<forall>a. equiv (liftR (intersect2 x y))
    (intersect (liftR x) (liftR y)))"
    by (simp add: Sets_liftR_intersect)
  show "\<And>x y. (\<forall>a. equiv (liftL (union1 (x a) (y a)))
    (union (liftL (x a)) (liftL (y a))))"
    by (simp add: Sets_liftL_union)
  show "\<And>x y. (\<forall>a. equiv (liftR (union2 x y))
    (union (liftR x) (liftR y)))"
    by (simp add: Sets_liftR_union)
  show "\<And>P. (\<forall>a. equiv (liftL (prop_inj1 P)) (prop_inj P))"
    by (simp add: Sets_liftL_prop_inj)
  show "\<And>P. (\<forall>a. equiv (liftR (prop_inj2 P)) (prop_inj P))"
    by (simp add: Sets_liftR_prop_inj)
  show "Proper ((\<lambda>F G. \<forall>a. included1 (F a) (G a)) \<Rightarrow>\<^sub>r (\<lambda>F G. \<forall>a. included (F a) (G a))) (\<lambda>F a. liftL (F a))"
    using Sets_liftL_mono unfolding Proper_def respectful_def by blast
  show "Proper (included2 \<Rightarrow>\<^sub>r (\<lambda>F G. \<forall>a. included (F a) (G a))) (\<lambda>y a. liftR y)"
    using Sets_liftR_mono unfolding Proper_def respectful_def by blast
qed

end

context SETS_PROD_Comp
begin

interpretation lift_SETS_PROD_Comp: SETS_PROD_Comp
  "\<lambda>F a. liftL_12 (F a)" "\<lambda>x a. liftR_12 x"
  liftL_23 liftR_23
  "\<lambda>F a. liftL_1_23 (F a)" "\<lambda>x a. liftR_1_23 x"
  "\<lambda>F a. liftL_12_3 (F a)" "\<lambda>x a. liftR_12_3 x"
  "\<lambda>F G. \<forall>a. equiv (F a) (G a)"
  by standard (simp_all add: Sets_liftL_liftL Sets_liftL_liftR Sets_liftR_liftR)

end

definition prod ::
  "('t \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow> ('t1 \<Rightarrow> 't) \<Rightarrow>
   ('t2 \<Rightarrow> 't) \<Rightarrow> 't1 \<Rightarrow> 't2 \<Rightarrow> 't" where
  "prod intersect liftL liftR x y = intersect (liftL x) (liftR y)"

locale SETS_PROD_Distr_Properties = SETS_PROD_Distr liftL liftR
    intersect1 intersect2 intersect union1 union2 union
    prop_inj1 prop_inj2 prop_inj equiv included1 included2 included
  for liftL :: "'t1 \<Rightarrow> 't" and liftR :: "'t2 \<Rightarrow> 't"
    and intersect1 :: "'t1 \<Rightarrow> 't1 \<Rightarrow> 't1"
    and intersect2 :: "'t2 \<Rightarrow> 't2 \<Rightarrow> 't2"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union1 :: "'t1 \<Rightarrow> 't1 \<Rightarrow> 't1"
    and union2 :: "'t2 \<Rightarrow> 't2 \<Rightarrow> 't2"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and prop_inj1 :: "bool \<Rightarrow> 't1"
    and prop_inj2 :: "bool \<Rightarrow> 't2"
    and prop_inj :: "bool \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included1 :: "'t1 \<Rightarrow> 't1 \<Rightarrow> bool"
    and included2 :: "'t2 \<Rightarrow> 't2 \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool" +
  fixes full1 :: 't1 and full2 :: 't2 and full :: 't
    and empty1 :: 't1 and empty2 :: 't2 and empty :: 't
    and equiv1 :: "'t1 \<Rightarrow> 't1 \<Rightarrow> bool"
    and equiv2 :: "'t2 \<Rightarrow> 't2 \<Rightarrow> bool"
  assumes equiv1_order:
      "\<forall>a b. equiv1 a b \<longleftrightarrow> (included1 a b \<and> included1 b a)"
    and equiv2_order:
      "\<forall>a b. equiv2 a b \<longleftrightarrow> (included2 a b \<and> included2 b a)"
    and equiv_order:
      "\<forall>a b. equiv a b \<longleftrightarrow> (included a b \<and> included b a)"
    and equiv_refl: "equiv a a"
    and equiv_sym: "equiv a b \<Longrightarrow> equiv b a"
    and equiv_trans: "equiv a b \<Longrightarrow> equiv b c \<Longrightarrow> equiv a c"
    and prop1_full: "equiv1 (prop_inj1 True) full1"
    and prop2_full: "equiv2 (prop_inj2 True) full2"
    and prop_full: "equiv (prop_inj True) full"
    and prop1_empty: "equiv1 (prop_inj1 False) empty1"
    and prop2_empty: "equiv2 (prop_inj2 False) empty2"
    and prop_empty: "equiv (prop_inj False) empty"
    and intersect_full_r: "equiv (intersect x full) x"
    and intersect_full_l: "equiv (intersect full x) x"
    and intersect_empty_r: "equiv (intersect x empty) empty"
    and intersect_empty_l: "equiv (intersect empty x) empty"
    and intersect_union_distr_r:
      "equiv (intersect (union x y) z)
        (union (intersect x z) (intersect y z))"
    and intersect_union_distr_l:
      "equiv (intersect x (union y z))
        (union (intersect x y) (intersect x z))"
    and intersect_congr_left:
      "equiv a b \<Longrightarrow> equiv (intersect a c) (intersect b c)"
    and intersect_congr_right:
      "equiv a b \<Longrightarrow> equiv (intersect c a) (intersect c b)"
begin

interpretation Prop_SETS_PROD_Comp: SETS_PROD_Comp
  prop_inj1 id liftL liftR prop_inj id liftL liftR equiv
proof standard
  show "\<And>x. equiv (prop_inj x) (liftL (prop_inj1 x))"
    by (rule equiv_sym[OF Sets_liftL_prop_inj])
  show "\<And>x. equiv (liftL (id x)) (id (liftL x))"
    by (simp add: equiv_refl)
  show "\<And>x. equiv (id (liftR x)) (liftR x)"
    by (simp add: equiv_refl)
qed

lemma liftL_congr_internal:
  "equiv1 x y \<Longrightarrow> equiv (liftL x) (liftL y)"
  using equiv1_order equiv_order Sets_liftL_mono[proper_rule] by blast

lemma liftR_congr_internal:
  "equiv2 x y \<Longrightarrow> equiv (liftR x) (liftR y)"
  using equiv2_order equiv_order Sets_liftR_mono[proper_rule] by blast

lemma Sets_liftL_full: "equiv (liftL full1) full"
proof -
  have source_rev: "equiv1 full1 (prop_inj1 True)"
    using equiv1_order prop1_full by blast
  have first: "equiv (liftL full1) (liftL (prop_inj1 True))"
    by (rule liftL_congr_internal[OF source_rev])
  have second: "equiv (liftL (prop_inj1 True)) (prop_inj True)"
    by (rule Sets_liftL_prop_inj)
  show ?thesis by (rule equiv_trans[OF first equiv_trans[OF second prop_full]])
qed

lemma Sets_liftR_full: "equiv (liftR full2) full"
proof -
  have source_rev: "equiv2 full2 (prop_inj2 True)"
    using equiv2_order prop2_full by blast
  have first: "equiv (liftR full2) (liftR (prop_inj2 True))"
    by (rule liftR_congr_internal[OF source_rev])
  have second: "equiv (liftR (prop_inj2 True)) (prop_inj True)"
    by (rule Sets_liftR_prop_inj)
  show ?thesis by (rule equiv_trans[OF first equiv_trans[OF second prop_full]])
qed

lemma Sets_liftL_empty: "equiv (liftL empty1) empty"
proof -
  have source_rev: "equiv1 empty1 (prop_inj1 False)"
    using equiv1_order prop1_empty by blast
  have first: "equiv (liftL empty1) (liftL (prop_inj1 False))"
    by (rule liftL_congr_internal[OF source_rev])
  have second: "equiv (liftL (prop_inj1 False)) (prop_inj False)"
    by (rule Sets_liftL_prop_inj)
  show ?thesis by (rule equiv_trans[OF first equiv_trans[OF second prop_empty]])
qed

lemma Sets_liftR_empty: "equiv (liftR empty2) empty"
proof -
  have source_rev: "equiv2 empty2 (prop_inj2 False)"
    using equiv2_order prop2_empty by blast
  have first: "equiv (liftR empty2) (liftR (prop_inj2 False))"
    by (rule liftR_congr_internal[OF source_rev])
  have second: "equiv (liftR (prop_inj2 False)) (prop_inj False)"
    by (rule Sets_liftR_prop_inj)
  show ?thesis by (rule equiv_trans[OF first equiv_trans[OF second prop_empty]])
qed

lemma Sets_prod_union_distr_r:
  "equiv (SetProd.prod intersect liftL liftR (union1 x y) z)
    (union (SetProd.prod intersect liftL liftR x z) (SetProd.prod intersect liftL liftR y z))"
proof -
  have lifted:
    "equiv (liftL (union1 x y)) (union (liftL x) (liftL y))"
    by (rule Sets_liftL_union)
  have first:
    "equiv (intersect (liftL (union1 x y)) (liftR z))
      (intersect (union (liftL x) (liftL y)) (liftR z))"
    by (rule intersect_congr_left[OF lifted])
  show ?thesis unfolding SetProd.prod_def
    by (rule equiv_trans[OF first intersect_union_distr_r])
qed

lemma Sets_prod_union_distr_l:
  "equiv (SetProd.prod intersect liftL liftR x (union2 y z))
    (union (SetProd.prod intersect liftL liftR x y) (SetProd.prod intersect liftL liftR x z))"
proof -
  have lifted: "equiv (liftR (union2 y z)) (union (liftR y) (liftR z))"
    by (rule Sets_liftR_union)
  have first:
    "equiv (intersect (liftL x) (liftR (union2 y z)))
      (intersect (liftL x) (union (liftR y) (liftR z)))"
    by (rule intersect_congr_right[OF lifted])
  show ?thesis unfolding SetProd.prod_def
    by (rule equiv_trans[OF first intersect_union_distr_l])
qed

end

context SETS_PROD_Comp
begin

lemma Sets_prod_assoc:
  assumes distr_left:
      "\<And>a b. equiv (liftL_12_3 (intersect12 a b))
        (intersect (liftL_12_3 a) (liftL_12_3 b))"
    and distr_right:
      "\<And>a b. equiv (liftR_1_23 (intersect23 a b))
        (intersect (liftR_1_23 a) (liftR_1_23 b))"
    and congr_left: "\<And>a b c. equiv a b \<Longrightarrow> equiv (intersect a c) (intersect b c)"
    and congr_right: "\<And>a b c. equiv a b \<Longrightarrow> equiv (intersect c a) (intersect c b)"
    and assoc: "\<And>a b c. equiv (intersect (intersect a b) c) (intersect a (intersect b c))"
    and sym: "\<And>a b. equiv a b \<Longrightarrow> equiv b a"
    and trans: "\<And>a b c. equiv a b \<Longrightarrow> equiv b c \<Longrightarrow> equiv a c"
  shows
    "equiv
      (SetProd.prod intersect liftL_12_3 liftR_12_3
        (SetProd.prod intersect12 liftL_12 liftR_12 x y) z)
      (SetProd.prod intersect liftL_1_23 liftR_1_23 x
        (SetProd.prod intersect23 liftL_23 liftR_23 y z))"
proof -
  let ?A = "liftL_1_23 x"
  let ?B = "liftR_1_23 (liftL_23 y)"
  let ?C = "liftR_1_23 (liftR_23 z)"
  have expand_left:
    "equiv
      (SetProd.prod intersect liftL_12_3 liftR_12_3
        (SetProd.prod intersect12 liftL_12 liftR_12 x y) z)
      (intersect (intersect (liftL_12_3 (liftL_12 x))
        (liftL_12_3 (liftR_12 y))) (liftR_12_3 z))"
    unfolding SetProd.prod_def
    by (rule congr_left[OF distr_left])
  have components:
    "equiv
      (intersect (intersect (liftL_12_3 (liftL_12 x))
        (liftL_12_3 (liftR_12 y))) (liftR_12_3 z))
      (intersect (intersect ?A ?B) ?C)"
  proof -
    have a: "equiv (liftL_12_3 (liftL_12 x)) ?A"
      by (rule sym[OF Sets_liftL_liftL])
    have b: "equiv (liftL_12_3 (liftR_12 y)) ?B"
      by (rule Sets_liftL_liftR)
    have c: "equiv (liftR_12_3 z) ?C"
      by (rule sym[OF Sets_liftR_liftR])
    have ab:
      "equiv (intersect (liftL_12_3 (liftL_12 x)) (liftL_12_3 (liftR_12 y)))
        (intersect ?A ?B)"
      by (rule trans[OF congr_left[OF a] congr_right[OF b]])
    show ?thesis by (rule trans[OF congr_left[OF ab] congr_right[OF c]])
  qed
  have associate: "equiv (intersect (intersect ?A ?B) ?C) (intersect ?A (intersect ?B ?C))"
    by (rule assoc)
  have fold_right:
    "equiv (intersect ?A (intersect ?B ?C))
      (SetProd.prod intersect liftL_1_23 liftR_1_23 x
        (SetProd.prod intersect23 liftL_23 liftR_23 y z))"
  proof -
    have inner:
      "equiv (intersect ?B ?C) (liftR_1_23 (intersect23 (liftL_23 y) (liftR_23 z)))"
      by (rule sym[OF distr_right])
    show ?thesis unfolding SetProd.prod_def by (rule congr_right[OF inner])
  qed
  show ?thesis
    by (rule trans[OF expand_left trans[OF components trans[OF associate fold_right]]])
qed

end

context SETS_PROD_Distr_Properties
begin

lemma Sets_prod_empty: "equiv (SetProd.prod intersect liftL liftR x empty2) empty"
proof -
  have lifted: "equiv (liftR empty2) empty" by (rule Sets_liftR_empty)
  have first: "equiv (SetProd.prod intersect liftL liftR x empty2) (intersect (liftL x) empty)"
    unfolding SetProd.prod_def by (rule intersect_congr_right[OF lifted])
  show ?thesis by (rule equiv_trans[OF first intersect_empty_r])
qed

lemma Sets_empty_prod: "equiv (SetProd.prod intersect liftL liftR empty1 x) empty"
proof -
  have lifted: "equiv (liftL empty1) empty" by (rule Sets_liftL_empty)
  have first: "equiv (SetProd.prod intersect liftL liftR empty1 x) (intersect empty (liftR x))"
    unfolding SetProd.prod_def by (rule intersect_congr_left[OF lifted])
  show ?thesis by (rule equiv_trans[OF first intersect_empty_l])
qed

lemma Sets_prod_full: "equiv (SetProd.prod intersect liftL liftR x full2) (liftL x)"
proof -
  have lifted: "equiv (liftR full2) full" by (rule Sets_liftR_full)
  have first: "equiv (SetProd.prod intersect liftL liftR x full2) (intersect (liftL x) full)"
    unfolding SetProd.prod_def by (rule intersect_congr_right[OF lifted])
  show ?thesis by (rule equiv_trans[OF first intersect_full_r])
qed

lemma Sets_full_prod: "equiv (SetProd.prod intersect liftL liftR full1 x) (liftR x)"
proof -
  have lifted: "equiv (liftL full1) full" by (rule Sets_liftL_full)
  have first: "equiv (SetProd.prod intersect liftL liftR full1 x) (intersect full (liftR x))"
    unfolding SetProd.prod_def by (rule intersect_congr_left[OF lifted])
  show ?thesis by (rule equiv_trans[OF first intersect_full_l])
qed

end

context SETS_Properties
begin

interpretation Prop_SETS_PROD_Distr: SETS_PROD_Distr
  prop_inj id "(\<and>)" intersect intersect "(\<or>)" union union
  id prop_inj prop_inj equiv "(\<longrightarrow>)" included included
proof standard
  show "\<And>x y. equiv (prop_inj (x \<and> y)) (intersect (prop_inj x) (prop_inj y))"
    by (rule Sets_prop_inj_and)
  show "\<And>x y. equiv (id (intersect x y)) (intersect (id x) (id y))"
    by (simp add: Sets_equiv_refl)
  show "\<And>x y. equiv (prop_inj (x \<or> y)) (union (prop_inj x) (prop_inj y))"
    by (rule Sets_prop_inj_or)
  show "\<And>x y. equiv (id (union x y)) (union (id x) (id y))"
    by (simp add: Sets_equiv_refl)
  show "\<And>P. equiv (prop_inj (id P)) (prop_inj P)"
    by (simp add: Sets_equiv_refl)
  show "\<And>P. equiv (id (prop_inj P)) (prop_inj P)"
    by (simp add: Sets_equiv_refl)
  show "Proper ((\<longrightarrow>) \<Rightarrow>\<^sub>r included) prop_inj"
    by (rule Sets_prop_inj_mono)
  show "Proper (included \<Rightarrow>\<^sub>r included) id"
    by (simp add: Proper_def respectful_def)
qed

end

context SETS_PROD_Distr
begin

lemma Sets_liftL_congr:
  assumes source_equiv: "\<forall>a b. equiv1 a b \<longleftrightarrow> (included1 a b \<and> included1 b a)"
    and target_equiv: "\<forall>a b. equiv a b \<longleftrightarrow> (included a b \<and> included b a)"
  shows "Proper (equiv1 \<Rightarrow>\<^sub>r equiv) liftL"
  using source_equiv target_equiv Sets_liftL_mono
  unfolding Proper_def respectful_def by blast

lemma Sets_liftR_congr:
  assumes source_equiv: "\<forall>a b. equiv2 a b \<longleftrightarrow> (included2 a b \<and> included2 b a)"
    and target_equiv: "\<forall>a b. equiv a b \<longleftrightarrow> (included a b \<and> included b a)"
  shows "Proper (equiv2 \<Rightarrow>\<^sub>r equiv) liftR"
  using source_equiv target_equiv Sets_liftR_mono
  unfolding Proper_def respectful_def by blast

lemma Sets_prod_mono:
  assumes inter_mono:
    "Proper (included \<Rightarrow>\<^sub>r (included \<Rightarrow>\<^sub>r included)) intersect"
  shows "Proper (included1 \<Rightarrow>\<^sub>r (included2 \<Rightarrow>\<^sub>r included))
    (SetProd.prod intersect liftL liftR)"
  using inter_mono Sets_liftL_mono Sets_liftR_mono
  unfolding SetProd.prod_def Proper_def respectful_def by blast

lemma Sets_prod_equiv_congr:
  assumes source1: "\<forall>a b. equiv1 a b \<longleftrightarrow> (included1 a b \<and> included1 b a)"
    and source2: "\<forall>a b. equiv2 a b \<longleftrightarrow> (included2 a b \<and> included2 b a)"
    and target: "\<forall>a b. equiv a b \<longleftrightarrow> (included a b \<and> included b a)"
    and inter_mono:
      "Proper (included \<Rightarrow>\<^sub>r (included \<Rightarrow>\<^sub>r included)) intersect"
    and x: "equiv1 x x'" and y: "equiv2 y y'"
  shows "equiv (SetProd.prod intersect liftL liftR x y)
    (SetProd.prod intersect liftL liftR x' y')"
proof -
  have sx: "included1 x x' \<and> included1 x' x" using source1 x by blast
  have sy: "included2 y y' \<and> included2 y' y" using source2 y by blast
  have both:
    "included (SetProd.prod intersect liftL liftR x y) (SetProd.prod intersect liftL liftR x' y') \<and>
     included (SetProd.prod intersect liftL liftR x' y') (SetProd.prod intersect liftL liftR x y)"
    using sx sy by (auto intro: Sets_prod_mono[OF inter_mono, proper_rule])
  show ?thesis using target both by blast
qed

lemma Sets_prod_congr:
  assumes inter_mono:
    "Proper (included \<Rightarrow>\<^sub>r (included \<Rightarrow>\<^sub>r included)) intersect"
  shows "Proper (included1 \<Rightarrow>\<^sub>r (included2 \<Rightarrow>\<^sub>r included))
    (SetProd.prod intersect liftL liftR)"
  by (rule Sets_prod_mono[OF inter_mono])

end

definition G :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a" where
  "G F = F"

definition H :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a" where
  "H F x = F (F x)"

method any_prod = (simp add: SetProd.prod_def)
method SETS_PROD_simplify_rec =
  (simp add: SetProd.prod_def G_def H_def)
method SIMPLIFY_TAC = (SETS_PROD_simplify_rec)
method add_MarkerWrapper_rec = (simp add: G_def H_def)
method ADD_MARKER_WRAPPER_TAC = (add_MarkerWrapper_rec)

ML \<open>
structure QCP_SetProd_Automation =
struct
  fun any_prod ctxt left right =
    let
      val (left_type, left_result) = Term.dest_funT (fastype_of left);
      val (right_type, right_result) = Term.dest_funT (fastype_of right);
      val _ =
        if left_result = HOLogic.boolT andalso right_result = HOLogic.boolT
        then ()
        else error "any_prod: both arguments must be predicates";
      val pair_type = HOLogic.mk_prodT (left_type, right_type);
      val pair = Bound 0;
      val first =
        Const (@{const_name fst}, pair_type --> left_type) $ pair;
      val second =
        Const (@{const_name snd}, pair_type --> right_type) $ pair;
      val body = HOLogic.mk_conj
        (left $ first, right $ second);
    in Abs ("pair", pair_type, body) end;

  fun simplify_rec ctxt term =
    QCP_SimpleC_Term_Rewrite.rewrite_with ctxt ["SetProd.prod_def"] term;

  fun add_marker_wrapper_rec ctxt term =
    QCP_SimpleC_Term_Rewrite.rewrite_with ctxt
        ["MarkerWrapper0_def", "MarkerWrapper1_def", "MarkerWrapper1N_def",
         "MarkerWrapper1i_def", "MarkerWrapper2_def", "MarkerWrapper2t_def"] term;

  val SETS_PROD_simplify_rec = simplify_rec;
  val SIMPLIFY_TAC = simplify_rec;
  val add_MarkerWrapper_rec = add_marker_wrapper_rec;
  val ADD_MARKER_WRAPPER_TAC = add_marker_wrapper_rec;
end
\<close>

unbundle no proper_relation_syntax

end
