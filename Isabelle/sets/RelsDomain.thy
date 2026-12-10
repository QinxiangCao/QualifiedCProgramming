theory RelsDomain
  imports "./SetProd"
    "./Support/RelsDomain_Derived_Properties"
    "./Support/RelsDomain_Lift_Properties"
    "./Support/RelsDomain_Lift_Assoc"
    "HOL-Library.Stream" "HOL-Eisbach.Eisbach"
begin

unbundle proper_relation_syntax


locale Rels

text \<open>Child locale declarations are static module members and remain
  global, each inheriting the assumption-free Rels module locale.\<close>
setup \<open>Sign.add_path "Rels"\<close>

locale ACCUM = Rels + fixes app :: "'i1 \<Rightarrow> 'i2 \<Rightarrow> 'i"
locale ACCUM_NIL = Rels + fixes nil :: 'i
locale ACCUM_EQ = Rels + fixes i_equiv :: "'i \<Rightarrow> 'i \<Rightarrow> bool"

locale PRE_RELS = Rels + fixes concat_aux :: "'r \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 't"
locale PRE_RELS_ID = Rels + fixes id_aux :: "'a \<Rightarrow> 'r"
locale RELS = Rels + fixes concat :: "'r \<Rightarrow> 's \<Rightarrow> 't"
locale RELS_ID = Rels + fixes id :: 'r
locale RELS_TEST = Rels + fixes test :: "'s \<Rightarrow> 'r"

setup \<open>Sign.parent_path\<close>

interpretation Prop_PRE_RELS_ID: PRE_RELS_ID "(=)"
  by unfold_locales

locale SETS_Rels_Context = SETS_Index full empty prop_inj complement intersect union
    equiv included indexed_intersect indexed_union
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't" and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
begin

interpretation Prop_PRE_RELS: PRE_RELS
  "\<lambda>X Y a. intersect (prop_inj (X a)) Y"
  by unfold_locales

end


locale Derived_RELS_Context = SETS_Rels_Context full empty prop_inj complement
    intersect union indexed_intersect indexed_union equiv included + PRE_RELS concat_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't" and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and concat_aux :: "'r \<Rightarrow> 's \<Rightarrow> 'i \<Rightarrow> 't"
begin

interpretation Derived_RELS: RELS
  "\<lambda>X Y a. indexed_union (\<lambda>b. concat_aux (X a) (Y b) b)"
  by unfold_locales

end

locale Rels_ID_Context = SETS_Rels_Context full empty prop_inj complement
    intersect union indexed_intersect indexed_union equiv included + PRE_RELS_ID id_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't" and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and id_aux :: "'a \<Rightarrow> 't"
begin

interpretation lift_PRE_RELS_ID: PRE_RELS_ID
  "\<lambda>a i. intersect (prop_inj (i = nil_index)) (id_aux a)"
  for nil_index :: 'i
  by unfold_locales

interpretation Derived_RELS_ID: RELS_ID id_aux by unfold_locales
interpretation Derived_RELS_TEST: RELS_TEST
  "\<lambda>P. Sets.filter1 prop_inj intersect P id_aux"
  by unfold_locales

end


locale Lift_PRE_RELS_Context = Derived_RELS_Context full empty prop_inj complement
    intersect union indexed_intersect indexed_union equiv included concat_aux + ACCUM app
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't" and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and concat_aux :: "'r \<Rightarrow> 's \<Rightarrow> 'i \<Rightarrow> 't"
    and app :: "'i1 \<Rightarrow> 'i2 \<Rightarrow> 'i"
    and indexed_union1 :: "('i1 \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union2 :: "('i2 \<Rightarrow> 't) \<Rightarrow> 't"
begin

interpretation lift_PRE_RELS: PRE_RELS
  "\<lambda>X Y a i. indexed_union2 (\<lambda>i2. indexed_union1 (\<lambda>i1.
    intersect (prop_inj (app i1 i2 = i)) (concat_aux (X i1) (Y i2) a)))"
  by unfold_locales

end

locale ACCUM_Assoc =
  A12: Rels.ACCUM app12 + A23: Rels.ACCUM app23 + A12_3: Rels.ACCUM app12_3 + A1_23: Rels.ACCUM app1_23
  for app12 :: "'i1 \<Rightarrow> 'i2 \<Rightarrow> 'i12"
    and app23 :: "'i2 \<Rightarrow> 'i3 \<Rightarrow> 'i23"
    and app12_3 :: "'i12 \<Rightarrow> 'i3 \<Rightarrow> 'i123"
    and app1_23 :: "'i1 \<Rightarrow> 'i23 \<Rightarrow> 'i123" +
  assumes Rels_app_assoc: "app12_3 (app12 i1 i2) i3 = app1_23 i1 (app23 i2 i3)"

locale ACCUM_LeftId =
  Rels.ACCUM app + Rels.ACCUM_NIL nil
  for app :: "'i1 \<Rightarrow> 'i2 \<Rightarrow> 'i2" and nil :: 'i1 +
  assumes Rels_app_nil_l_setoid: "app nil i = i"

locale ACCUM_RightId =
  Rels.ACCUM app + Rels.ACCUM_NIL nil
  for app :: "'i1 \<Rightarrow> 'i2 \<Rightarrow> 'i1" and nil :: 'i2 +
  assumes Rels_app_nil_r_setoid: "app i nil = i"

locale PRE_RELS_Properties = PRE_RELS concat_aux
  for concat_aux :: "'r \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 't" +
  fixes unionR :: "'r \<Rightarrow> 'r \<Rightarrow> 'r"
    and unionS :: "'s \<Rightarrow> 's \<Rightarrow> 's"
    and unionT :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equivT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and includedR :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and includedS :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and includedT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes Rels_concat_union_distr_r_aux:
      "equivT (concat_aux (unionR x1 x2) y a)
        (unionT (concat_aux x1 y a) (concat_aux x2 y a))"
    and Rels_concat_union_distr_l_aux:
      "equivT (concat_aux x (unionS y1 y2) a)
        (unionT (concat_aux x y1 a) (concat_aux x y2 a))"
    and Rels_concat_mono_aux:
      "Proper (includedR \<Rightarrow>\<^sub>r (includedS \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r includedT))) concat_aux"

text \<open>
  Complete, pointwise-polymorphic form of Rocq's @{text PRE_RELS_Properties}.
  The type @{typ 'q} is one chosen index type for the two indexed-union laws;
  consumers needing another binder type instantiate the locale again.
\<close>

locale Complete_PRE_RELS_Properties =
  PRE_RELS_Properties concat_aux unionR unionS unionT equivT
    includedR includedS includedT
  for concat_aux :: "'r \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 't"
    and unionR :: "'r \<Rightarrow> 'r \<Rightarrow> 'r"
    and unionS :: "'s \<Rightarrow> 's \<Rightarrow> 's"
    and unionT :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equivT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and includedR :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and includedS :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and includedT :: "'t \<Rightarrow> 't \<Rightarrow> bool" +
  fixes prop_injR :: "bool \<Rightarrow> 'r"
    and prop_injS :: "bool \<Rightarrow> 's"
    and prop_injT :: "bool \<Rightarrow> 't"
    and intersectR :: "'r \<Rightarrow> 'r \<Rightarrow> 'r"
    and intersectS :: "'s \<Rightarrow> 's \<Rightarrow> 's"
    and intersectT :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_unionR :: "('q \<Rightarrow> 'r) \<Rightarrow> 'r"
    and indexed_unionS :: "('q \<Rightarrow> 's) \<Rightarrow> 's"
    and indexed_unionT :: "('q \<Rightarrow> 't) \<Rightarrow> 't"
    and general_unionR :: "('r \<Rightarrow> bool) \<Rightarrow> 'r"
    and general_unionS :: "('s \<Rightarrow> bool) \<Rightarrow> 's"
    and general_unionT :: "('t \<Rightarrow> bool) \<Rightarrow> 't"
  assumes Rels_concat_indexed_union_distr_r_aux:
      "\<And>(X::'q \<Rightarrow> 'r) y a.
       equivT (concat_aux (indexed_unionR X) y a)
        (indexed_unionT (\<lambda>q. concat_aux (X q) y a))"
    and Rels_concat_indexed_union_distr_l_aux:
      "\<And>x (Y::'q \<Rightarrow> 's) a.
       equivT (concat_aux x (indexed_unionS Y) a)
        (indexed_unionT (\<lambda>q. concat_aux x (Y q) a))"
    and Rels_concat_prop_inj_intersect_l_aux:
      "\<And>x P y a. equivT (concat_aux x (intersectS (prop_injS P) y) a)
        (intersectT (prop_injT P) (concat_aux x y a))"
    and Rels_concat_prop_inj_intersect_r_aux:
      "\<And>P x y a. equivT (concat_aux (intersectR (prop_injR P) x) y a)
        (intersectT (prop_injT P) (concat_aux x y a))"
    and Rels_concat_general_union_distr_r_aux:
      "\<And>(X::'r \<Rightarrow> bool) y a.
       equivT (concat_aux (general_unionR X) y a)
        (general_unionT
          (\<lambda>z. \<exists>x. X x \<and> z=concat_aux x y a))"
    and Rels_concat_general_union_distr_l_aux:
      "\<And>x (Y::'s \<Rightarrow> bool) a.
       equivT (concat_aux x (general_unionS Y) a)
        (general_unionT
          (\<lambda>z. \<exists>y. Y y \<and> z=concat_aux x y a))"

locale RELS_Properties = RELS concat
  for concat :: "'r \<Rightarrow> 's \<Rightarrow> 't" +
  fixes unionR :: "'r \<Rightarrow> 'r \<Rightarrow> 'r"
    and unionS :: "'s \<Rightarrow> 's \<Rightarrow> 's"
    and unionT :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equivT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and includedR :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and includedS :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and includedT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes Rels_concat_union_distr_r:
      "equivT (concat (unionR x1 x2) y) (unionT (concat x1 y) (concat x2 y))"
    and Rels_concat_union_distr_l:
      "equivT (concat x (unionS y1 y2)) (unionT (concat x y1) (concat x y2))"
    and Rels_concat_mono:
      "Proper (includedR \<Rightarrow>\<^sub>r (includedS \<Rightarrow>\<^sub>r includedT)) concat"

text \<open>
  Full pointwise form of Rocq's @{text RELS_Properties}.  As above, @{typ 'q}
  is explicit because HOL operations cannot quantify over a type universe.
\<close>

locale RELS_Full_Properties =
  RELS_Properties concat unionR unionS unionT equivT includedR includedS includedT
  for concat :: "'r \<Rightarrow> 's \<Rightarrow> 't"
    and unionR :: "'r \<Rightarrow> 'r \<Rightarrow> 'r"
    and unionS :: "'s \<Rightarrow> 's \<Rightarrow> 's"
    and unionT :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equivT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and includedR :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and includedS :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and includedT :: "'t \<Rightarrow> 't \<Rightarrow> bool" +
  fixes indexed_unionR :: "('q \<Rightarrow> 'r) \<Rightarrow> 'r"
    and indexed_unionS :: "('q \<Rightarrow> 's) \<Rightarrow> 's"
    and indexed_unionT :: "('q \<Rightarrow> 't) \<Rightarrow> 't"
    and general_unionR :: "('r \<Rightarrow> bool) \<Rightarrow> 'r"
    and general_unionS :: "('s \<Rightarrow> bool) \<Rightarrow> 's"
    and general_unionT :: "('t \<Rightarrow> bool) \<Rightarrow> 't"
  assumes Rels_concat_indexed_union_distr_r:
      "\<And>(X::'q \<Rightarrow> 'r) y. equivT (concat (indexed_unionR X) y)
        (indexed_unionT (\<lambda>q. concat (X q) y))"
    and Rels_concat_indexed_union_distr_l:
      "\<And>x (Y::'q \<Rightarrow> 's). equivT (concat x (indexed_unionS Y))
        (indexed_unionT (\<lambda>q. concat x (Y q)))"
    and Rels_concat_general_union_distr_r:
      "\<And>(X::'r \<Rightarrow> bool) y. equivT (concat (general_unionR X) y)
        (general_unionT (\<lambda>z. \<exists>x. X x \<and> z=concat x y))"
    and Rels_concat_general_union_distr_l:
      "\<And>x (Y::'s \<Rightarrow> bool). equivT (concat x (general_unionS Y))
        (general_unionT (\<lambda>z. \<exists>y. Y y \<and> z=concat x y))"

context SETS_Properties
begin

lemma prop_pre_concat_union_r:
  "equiv
    (intersect (prop_inj (P a \<or> Q a)) y)
    (union (intersect (prop_inj (P a)) y) (intersect (prop_inj (Q a)) y))"
proof -
  have prop_eq: "equiv (prop_inj (P a \<or> Q a))
    (union (prop_inj (P a)) (prop_inj (Q a)))"
    by (rule Sets_prop_inj_or)
  have first:
    "equiv (intersect (prop_inj (P a \<or> Q a)) y)
      (intersect (union (prop_inj (P a)) (prop_inj (Q a))) y)"
    by (rule Sets_intersect_congr[proper_rule, OF prop_eq Sets_equiv_refl])
  show ?thesis by (rule Sets_equiv_trans[OF first Sets_intersect_union_distr_r])
qed

lemma prop_pre_concat_union_l:
  "equiv (intersect (prop_inj (P a)) (union y z))
    (union (intersect (prop_inj (P a)) y) (intersect (prop_inj (P a)) z))"
  by (rule Sets_intersect_union_distr_l)

lemma prop_pre_concat_mono:
  assumes point: "\<forall>a. P a \<longrightarrow> Q a" and yz: "included y z"
  shows "included (intersect (prop_inj (P a)) y)
    (intersect (prop_inj (Q a)) z)"
proof -
  have pp: "included (prop_inj (P a)) (prop_inj (Q a))"
    by (rule Sets_prop_inj_mono[proper_rule]; use point in blast)
  show ?thesis by (rule Sets_intersect_mono[proper_rule, OF pp yz])
qed

interpretation Prop_PRE_RELS_Properties: PRE_RELS_Properties
  "\<lambda>X Y a. intersect (prop_inj (X a)) Y"
  "\<lambda>P Q a. P a \<or> Q a" union union equiv
  "\<lambda>P Q. \<forall>a. P a \<longrightarrow> Q a" included included
  apply standard
  subgoal by (rule prop_pre_concat_union_r)
  subgoal by (rule prop_pre_concat_union_l)
  subgoal by (auto simp: Proper_def respectful_def intro: prop_pre_concat_mono)
  done

end

context PRE_RELS_Properties
begin

lemma Rels_concat_mono_aux':
  "Proper (includedR \<Rightarrow>\<^sub>r (includedS \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r includedT))) concat_aux"
  by (rule Rels_concat_mono_aux)

lemma Rels_concat_congr_aux:
  assumes equivR: "\<forall>a b. eqR a b \<longleftrightarrow> (includedR a b \<and> includedR b a)"
    and equivS: "\<forall>a b. eqS a b \<longleftrightarrow> (includedS a b \<and> includedS b a)"
    and equivT: "\<forall>a b. eqT a b \<longleftrightarrow> (includedT a b \<and> includedT b a)"
  shows "Proper (eqR \<Rightarrow>\<^sub>r (eqS \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r eqT))) concat_aux"
  using assms Rels_concat_mono_aux unfolding Proper_def respectful_def by auto

end


locale lift_PRE_RELS_Properties_Context =
  bridge_lift_PRE_RELS_Properties_Context
begin

theorem lift_PRE_RELS_Properties:
  "PRE_RELS_Properties
    lifted_concat
    (Sets.lift_union unionR) (Sets.lift_union unionS) (Sets.lift_union unionT)
    (Sets.lift_equiv equivT) (Sets.lift_included includedR)
    (Sets.lift_included includedS) (Sets.lift_included includedT)"
  apply (rule PRE_RELS_Properties.intro)
  subgoal by (rule bridge_Rels_concat_union_distr_r_aux)
  subgoal by (rule bridge_Rels_concat_union_distr_l_aux)
  subgoal by (auto simp: Proper_def respectful_def intro: bridge_Rels_concat_mono_aux)
  done


sublocale lift_PRE_RELS_Properties: PRE_RELS_Properties "lifted_concat" "(Sets.lift_union unionR)" "(Sets.lift_union unionS)" "(Sets.lift_union unionT)" "(Sets.lift_equiv equivT)" "(Sets.lift_included includedR)" "(Sets.lift_included includedS)" "(Sets.lift_included includedT)"
  by (rule lift_PRE_RELS_Properties)



end

locale Deriveds_RELS_Properties_Context =
  bridge_Deriveds_RELS_Properties_Context
begin

theorem Deriveds_RELS_Properties:
  "RELS_Properties
    derived_concat
    (Sets.lift_union unionR) (Sets.lift_union unionS) (Sets.lift_union unionT)
    (Sets.lift_equiv equivT) (Sets.lift_included includedR)
    (Sets.lift_included includedS) (Sets.lift_included includedT)"
  apply (rule RELS_Properties.intro)
  subgoal by (rule bridge_Rels_concat_union_distr_r)
  subgoal by (rule bridge_Rels_concat_union_distr_l)
  subgoal by (auto simp: Proper_def respectful_def intro: bridge_Rels_concat_mono)
  done


sublocale Deriveds_RELS_Properties: RELS_Properties "derived_concat" "(Sets.lift_union unionR)" "(Sets.lift_union unionS)" "(Sets.lift_union unionT)" "(Sets.lift_equiv equivT)" "(Sets.lift_included includedR)" "(Sets.lift_included includedS)" "(Sets.lift_included includedT)"
  by (rule Deriveds_RELS_Properties)



end

context RELS_Properties
begin

lemma Rels_concat_congr:
  assumes equivR: "\<forall>a b. eqR a b \<longleftrightarrow> (includedR a b \<and> includedR b a)"
    and equivS: "\<forall>a b. eqS a b \<longleftrightarrow> (includedS a b \<and> includedS b a)"
    and equivT: "\<forall>a b. eqT a b \<longleftrightarrow> (includedT a b \<and> includedT b a)"
  shows "Proper (eqR \<Rightarrow>\<^sub>r (eqS \<Rightarrow>\<^sub>r eqT)) concat"
  using assms Rels_concat_mono unfolding Proper_def respectful_def by auto

end

text \<open>
  The Rocq @{text RELS_Properties} class also contains distribution over
  general unions.  HOL cannot store a single operation polymorphic in every
  possible index type, so this locale makes the required union operations
  explicit for the relation carriers used by one interpretation.  It is the
  pointwise-polymorphic counterpart of the complete Rocq class, not an extra
  algebraic assumption.
\<close>

locale Complete_RELS_Properties = RELS_Properties concat unionR unionS unionT
    equivT includedR includedS includedT
  for concat :: "'r \<Rightarrow> 's \<Rightarrow> 't"
    and unionR :: "'r \<Rightarrow> 'r \<Rightarrow> 'r"
    and unionS :: "'s \<Rightarrow> 's \<Rightarrow> 's"
    and unionT :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equivT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and includedR :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and includedS :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and includedT :: "'t \<Rightarrow> 't \<Rightarrow> bool" +
  fixes emptyR :: 'r and emptyS :: 's and emptyT :: 't
    and equivR :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and equivS :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and general_unionR :: "('r \<Rightarrow> bool) \<Rightarrow> 'r"
    and general_unionS :: "('s \<Rightarrow> bool) \<Rightarrow> 's"
    and general_unionT :: "('t \<Rightarrow> bool) \<Rightarrow> 't"
  assumes equivT_trans:
      "equivT a b \<Longrightarrow> equivT b c \<Longrightarrow> equivT a c"
    and emptyR_general_union:
      "equivR emptyR (general_unionR (\<lambda>_. False))"
    and emptyS_general_union:
      "equivS emptyS (general_unionS (\<lambda>_. False))"
    and concat_congr_r:
      "equivR x x' \<Longrightarrow> equivT (concat x y) (concat x' y)"
    and concat_congr_l:
      "equivS y y' \<Longrightarrow> equivT (concat x y) (concat x y')"
    and concat_general_union_r:
      "equivT (concat (general_unionR X) y)
        (general_unionT (\<lambda>z. \<exists>x. X x \<and> z = concat x y))"
    and concat_general_union_l:
      "equivT (concat x (general_unionS Y))
        (general_unionT (\<lambda>z. \<exists>y. Y y \<and> z = concat x y))"
    and empty_general_unionT:
      "(\<And>z. \<not> F z) \<Longrightarrow> equivT (general_unionT F) emptyT"
begin

lemma Rels_concat_empty_r:
  "equivT (concat x emptyS) emptyT"
proof -
  have replace_empty:
      "equivT (concat x emptyS)
        (concat x (general_unionS (\<lambda>_. False)))"
    by (rule concat_congr_l[OF emptyS_general_union])
  have distribute:
      "equivT (concat x (general_unionS (\<lambda>_. False)))
        (general_unionT
          (\<lambda>z. \<exists>y. False \<and> z = concat x y))"
    by (rule concat_general_union_l)
  have empty_result:
      "equivT
        (general_unionT (\<lambda>z. \<exists>y. False \<and> z = concat x y))
        emptyT"
    by (rule empty_general_unionT) simp
  show ?thesis
    by (rule equivT_trans[OF replace_empty],
        rule equivT_trans[OF distribute empty_result])
qed

lemma Rels_concat_empty_l:
  "equivT (concat emptyR y) emptyT"
proof -
  have replace_empty:
      "equivT (concat emptyR y)
        (concat (general_unionR (\<lambda>_. False)) y)"
    by (rule concat_congr_r[OF emptyR_general_union])
  have distribute:
      "equivT (concat (general_unionR (\<lambda>_. False)) y)
        (general_unionT
          (\<lambda>z. \<exists>x. False \<and> z = concat x y))"
    by (rule concat_general_union_r)
  have empty_result:
      "equivT
        (general_unionT (\<lambda>z. \<exists>x. False \<and> z = concat x y))
        emptyT"
    by (rule empty_general_unionT) simp
  show ?thesis
    by (rule equivT_trans[OF replace_empty],
        rule equivT_trans[OF distribute empty_result])
qed

end

locale PRE_RELS_Assoc =
  C12: Rels.PRE_RELS concat12 + C12_3: Rels.PRE_RELS concat12_3 + C23: Rels.PRE_RELS concat23 + C1_23: Rels.PRE_RELS concat1_23
  for concat12 :: "'x1 \<Rightarrow> 'x2 \<Rightarrow> 'a12 \<Rightarrow> 'x12"
    and concat12_3 :: "'x12 \<Rightarrow> 'x3 \<Rightarrow> 'a23 \<Rightarrow> 'x123"
    and concat23 :: "'x2 \<Rightarrow> 'x3 \<Rightarrow> 'a23 \<Rightarrow> 'x23"
    and concat1_23 :: "'x1 \<Rightarrow> 'x23 \<Rightarrow> 'a12 \<Rightarrow> 'x123"
    and equiv :: "'x123 \<Rightarrow> 'x123 \<Rightarrow> bool" +
  assumes Rels_concat_assoc_aux:
    "equiv (concat12_3 (concat12 x y a12) z a23)
      (concat1_23 x (concat23 y z a23) a12)"

context SETS_Properties
begin

interpretation Prop_PRE_RELS_Assoc: PRE_RELS_Assoc
  "\<lambda>X Y a b. X a \<and> Y b"
  "\<lambda>XY z b. intersect (prop_inj (XY b)) z"
  "\<lambda>Y z b. intersect (prop_inj (Y b)) z"
  "\<lambda>X YZ a. intersect (prop_inj (X a)) YZ"
  equiv
proof standard
  fix x y z a b
  have prop_eq:
    "equiv (prop_inj (x a \<and> y b))
      (intersect (prop_inj (x a)) (prop_inj (y b)))"
    by (rule Sets_prop_inj_and)
  have step:
    "equiv (intersect (prop_inj (x a \<and> y b)) z)
      (intersect (intersect (prop_inj (x a)) (prop_inj (y b))) z)"
    by (rule Sets_intersect_congr[proper_rule, OF prop_eq Sets_equiv_refl])
  show "equiv (intersect (prop_inj (x a \<and> y b)) z)
    (intersect (prop_inj (x a)) (intersect (prop_inj (y b)) z))"
    by (rule Sets_equiv_trans[OF step Sets_intersect_assoc])
qed

end





















locale lift_PRE_RELS_Assoc_Context =
  bridge_lift_PRE_RELS_Assoc_Context
begin

theorem lift_PRE_RELS_Assoc:
  "PRE_RELS_Assoc lift12 lift12_3 lift23 lift1_23
    (Sets.lift_equiv equiv123)"
  apply (rule PRE_RELS_Assoc.intro)
  subgoal by (rule bridge_Rels_concat_assoc_aux)
  done


sublocale lift_PRE_RELS_Assoc: PRE_RELS_Assoc "lift12" "lift12_3" "lift23" "lift1_23" "(Sets.lift_equiv equiv123)"
  by (rule lift_PRE_RELS_Assoc)



end

locale RELS_Assoc =
  C12: Rels.RELS concat12 + C12_3: Rels.RELS concat12_3 + C23: Rels.RELS concat23 + C1_23: Rels.RELS concat1_23
  for concat12 :: "'x1 \<Rightarrow> 'x2 \<Rightarrow> 'x12"
    and concat12_3 :: "'x12 \<Rightarrow> 'x3 \<Rightarrow> 'x123"
    and concat23 :: "'x2 \<Rightarrow> 'x3 \<Rightarrow> 'x23"
    and concat1_23 :: "'x1 \<Rightarrow> 'x23 \<Rightarrow> 'x123"
    and equiv :: "'x123 \<Rightarrow> 'x123 \<Rightarrow> bool" +
  assumes Rels_concat_assoc:
    "equiv (concat12_3 (concat12 x y) z) (concat1_23 x (concat23 y z))"

locale Derived_RELS_Assoc_Context =
  PRE_RELS_Assoc concat12 concat12_3 concat23 concat1_23 equiv
  for concat12 :: "'x1 \<Rightarrow> 'x2 \<Rightarrow> 'a12 \<Rightarrow> 'x12"
    and concat12_3 :: "'x12 \<Rightarrow> 'x3 \<Rightarrow> 'a23 \<Rightarrow> 'x123"
    and concat23 :: "'x2 \<Rightarrow> 'x3 \<Rightarrow> 'a23 \<Rightarrow> 'x23"
    and concat1_23 :: "'x1 \<Rightarrow> 'x23 \<Rightarrow> 'a12 \<Rightarrow> 'x123"
    and equiv :: "'x123 \<Rightarrow> 'x123 \<Rightarrow> bool" +
  fixes union12 :: "('a12 \<Rightarrow> 'x12) \<Rightarrow> 'x12"
    and union23 :: "('a23 \<Rightarrow> 'x23) \<Rightarrow> 'x23"
    and union123_12 :: "('a12 \<Rightarrow> 'x123) \<Rightarrow> 'x123"
    and union123_23 :: "('a23 \<Rightarrow> 'x123) \<Rightarrow> 'x123"
  assumes equiv_refl: "equiv x x"
    and equiv_sym: "equiv x y \<Longrightarrow> equiv y x"
    and equiv_trans: "equiv x y \<Longrightarrow> equiv y z \<Longrightarrow> equiv x z"
    and union123_12_congr:
      "\<And>(F::'a12 \<Rightarrow> 'x123) (G::'a12 \<Rightarrow> 'x123).
       (\<And>a. equiv (F a) (G a)) \<Longrightarrow>
       equiv (union123_12 F) (union123_12 G)"
    and union123_23_congr:
      "\<And>(F::'a23 \<Rightarrow> 'x123) (G::'a23 \<Rightarrow> 'x123).
       (\<And>a. equiv (F a) (G a)) \<Longrightarrow>
       equiv (union123_23 F) (union123_23 G)"
    and union_interchange:
      "\<And>F::'a12 \<Rightarrow> 'a23 \<Rightarrow> 'x123.
       equiv (union123_23 (\<lambda>a23. union123_12 (\<lambda>a12. F a12 a23)))
        (union123_12 (\<lambda>a12. union123_23 (\<lambda>a23. F a12 a23)))"
    and concat12_3_union:
      "\<And>(F::'a12 \<Rightarrow> 'x12) z a23.
       equiv (concat12_3 (union12 F) z a23)
        (union123_12 (\<lambda>a12. concat12_3 (F a12) z a23))"
    and concat1_23_union:
      "\<And>x (F::'a23 \<Rightarrow> 'x23) a12.
       equiv (concat1_23 x (union23 F) a12)
        (union123_23 (\<lambda>a23. concat1_23 x (F a23) a12))"
begin

interpretation Derived_RELS_Assoc: RELS_Assoc
  "\<lambda>X Y b. union12 (\<lambda>a12. concat12 (X b) (Y a12) a12)"
  "\<lambda>XY Z b. union123_23
    (\<lambda>a23. concat12_3 (XY b) (Z a23) a23)"
  "\<lambda>Y Z a12. union23
    (\<lambda>a23. concat23 (Y a12) (Z a23) a23)"
  "\<lambda>X YZ b. union123_12
    (\<lambda>a12. concat1_23 (X b) (YZ a12) a12)"
  "\<lambda>F G. \<forall>b. equiv (F b) (G b)"
proof standard
  fix X Y Z
  show "\<forall>b. equiv
      (union123_23
        (\<lambda>a23. concat12_3
          (union12 (\<lambda>a12. concat12 (X b) (Y a12) a12))
          (Z a23) a23))
      (union123_12
        (\<lambda>a12. concat1_23 (X b)
          (union23 (\<lambda>a23. concat23 (Y a12) (Z a23) a23)) a12))"
  proof
    fix b
    let ?core =
      "\<lambda>a12 a23. concat12_3
        (concat12 (X b) (Y a12) a12) (Z a23) a23"
    let ?target =
      "\<lambda>a12 a23. concat1_23
        (X b) (concat23 (Y a12) (Z a23) a23) a12"
    have distribute_left:
        "equiv
          (union123_23
            (\<lambda>a23. concat12_3
              (union12 (\<lambda>a12. concat12 (X b) (Y a12) a12))
              (Z a23) a23))
          (union123_23 (\<lambda>a23. union123_12 (\<lambda>a12. ?core a12 a23)))"
      by (rule union123_23_congr; rule concat12_3_union)
    have interchange:
        "equiv
          (union123_23 (\<lambda>a23. union123_12 (\<lambda>a12. ?core a12 a23)))
          (union123_12 (\<lambda>a12. union123_23 (\<lambda>a23. ?core a12 a23)))"
      by (rule union_interchange)
    have associate:
        "equiv
          (union123_12 (\<lambda>a12. union123_23 (\<lambda>a23. ?core a12 a23)))
          (union123_12 (\<lambda>a12. union123_23 (\<lambda>a23. ?target a12 a23)))"
      by (rule union123_12_congr; rule union123_23_congr;
          rule Rels_concat_assoc_aux)
    have distribute_right:
        "equiv
          (union123_12 (\<lambda>a12. union123_23 (\<lambda>a23. ?target a12 a23)))
          (union123_12
            (\<lambda>a12. concat1_23 (X b)
              (union23 (\<lambda>a23. concat23 (Y a12) (Z a23) a23)) a12))"
      by (rule union123_12_congr; rule equiv_sym; rule concat1_23_union)
    show "equiv
        (union123_23
          (\<lambda>a23. concat12_3
            (union12 (\<lambda>a12. concat12 (X b) (Y a12) a12))
            (Z a23) a23))
        (union123_12
          (\<lambda>a12. concat1_23 (X b)
            (union23 (\<lambda>a23. concat23 (Y a12) (Z a23) a23)) a12))"
      by (rule equiv_trans[OF distribute_left],
          rule equiv_trans[OF interchange],
          rule equiv_trans[OF associate distribute_right])
  qed
qed

end

locale PRE_RELS_LeftId =
  Rels.PRE_RELS concat_aux + Rels.PRE_RELS_ID id_aux
  for concat_aux :: "'x \<Rightarrow> 'y \<Rightarrow> 'a \<Rightarrow> 'y"
    and id_aux :: "'a \<Rightarrow> 'x"
    and intersect :: "'y \<Rightarrow> 'y \<Rightarrow> 'y"
    and prop_inj :: "bool \<Rightarrow> 'y"
    and equiv :: "'y \<Rightarrow> 'y \<Rightarrow> bool" +
  assumes Rels_concat_id_l_aux:
    "equiv (concat_aux (id_aux a) y b) (intersect (prop_inj (a = b)) y)"

locale Prop_PRE_RELS_LeftId_Context = SETS_Rels_Context full empty prop_inj
    complement intersect union indexed_intersect indexed_union equiv included
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't" and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    +
  assumes base_equiv_refl: "equiv x x"
begin

interpretation Prop_PRE_RELS_LeftId: PRE_RELS_LeftId
  "\<lambda>X Y a. intersect (prop_inj (X a)) Y" "(=)" intersect prop_inj equiv
proof standard
  fix a b y
  show "equiv (intersect (prop_inj ((a = b))) y)
    (intersect (prop_inj (a = b)) y)"
    by (rule base_equiv_refl)
qed

end

locale PRE_RELS_RightId =
  Rels.PRE_RELS concat_aux + Rels.PRE_RELS_ID id_aux
  for concat_aux :: "'x \<Rightarrow> 'y \<Rightarrow> 'a \<Rightarrow> 'x"
    and id_aux :: "'a \<Rightarrow> 'y"
    and indexed_union :: "('a \<Rightarrow> 'x) \<Rightarrow> 'x"
    and equiv :: "'x \<Rightarrow> 'x \<Rightarrow> bool" +
  assumes Rels_concat_id_r_aux:
    "equiv (indexed_union (\<lambda>a. concat_aux x (id_aux a) a)) x"

interpretation Prop_PRE_RELS_RightId: PRE_RELS_RightId
  "\<lambda>X Y a b. X a \<and> Y b" "(=)"
  "\<lambda>F b. \<exists>a. F a b" "(=)"
proof standard
  fix X
  show "((\<lambda>b. \<exists>a. X a \<and> a = b) = X)"
    by (rule ext; auto)
qed

locale RELS_LeftId =
  Rels.RELS concat + Rels.RELS_ID id
  for concat :: "'x \<Rightarrow> 'y \<Rightarrow> 'y" and id :: 'x
    and equiv :: "'y \<Rightarrow> 'y \<Rightarrow> bool" +
  assumes Rels_concat_id_l: "equiv (concat id y) y"

locale RELS_RightId =
  Rels.RELS concat + Rels.RELS_ID id
  for concat :: "'x \<Rightarrow> 'y \<Rightarrow> 'x" and id :: 'y
    and equiv :: "'x \<Rightarrow> 'x \<Rightarrow> bool" +
  assumes Rels_concat_id_r: "equiv (concat x id) x"

locale RELS_TestSpec =
  Test: Rels.RELS_TEST test + Identity: Rels.RELS_ID id + Test1: Rels.RELS_TEST test1
  for test :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 't"
    and id :: "'a \<Rightarrow> 't"
    and test1 :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 't"
    and intersect :: "('a \<Rightarrow> 't) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> 'a \<Rightarrow> 't"
    and equiv :: "('a \<Rightarrow> 't) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> bool" +
  assumes Rels_test_spec: "equiv (test P) (intersect (test1 P) id)"

locale Derived_RELS_RightId_Context =
  Derived_RELS_Context full empty prop_inj complement intersect union
    indexed_intersect indexed_union equiv included
    concat_aux +
  Rels_ID_Context full empty prop_inj complement intersect union
    indexed_intersect indexed_union equiv included
    id_aux +
  PRE_RELS_RightId concat_aux id_aux indexed_union equiv
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't" and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('a \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('a \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and concat_aux :: "'t \<Rightarrow> 't \<Rightarrow> 'a \<Rightarrow> 't"
    and id_aux :: "'a \<Rightarrow> 't"
begin

interpretation Derived_RELS_RightId: RELS_RightId
  "\<lambda>X Y a. indexed_union (\<lambda>b. concat_aux (X a) (Y b) b)"
  id_aux "Sets.lift_equiv equiv"
proof standard
  fix X
  show "Sets.lift_equiv equiv
      (\<lambda>a. indexed_union (\<lambda>b. concat_aux (X a) (id_aux b) b)) X"
    unfolding Sets.lift_equiv_def by (rule allI; rule Rels_concat_id_r_aux)
qed

end

locale Derived_RELS_LeftId_Context =
  Derived_RELS_Context full empty prop_inj complement intersect union
    indexed_intersect indexed_union equiv included
    concat_aux +
  Rels_ID_Context full empty prop_inj complement intersect union
    indexed_intersect indexed_union equiv included
    id_aux +
  PRE_RELS_LeftId concat_aux id_aux intersect prop_inj equiv +
  SETS_Properties full empty prop_inj complement intersect union indexed_intersect
    indexed_union equiv included Qaux Paux conj_aux imply_aux forall_aux
    exists_aux inj_aux derives_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't" and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('a \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('a \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and Qaux :: "('t \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('t \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't \<Rightarrow> bool"
    and concat_aux :: "'t \<Rightarrow> 't \<Rightarrow> 'a \<Rightarrow> 't"
    and id_aux :: "'a \<Rightarrow> 't"
begin

interpretation Derived_RELS_LeftId: RELS_LeftId
  "\<lambda>X Y a. indexed_union (\<lambda>b. concat_aux (X a) (Y b) b)"
  id_aux "Sets.lift_equiv equiv"
proof standard
  fix Y
  show "Sets.lift_equiv equiv
      (\<lambda>a. indexed_union (\<lambda>b. concat_aux (id_aux a) (Y b) b)) Y"
    unfolding Sets.lift_equiv_def
  proof
    fix a
    show "equiv (indexed_union (\<lambda>b. concat_aux (id_aux a) (Y b) b))
        (Y a)"
      unfolding Sets_equiv_Sets_included
    proof (intro conjI)
      show "included (indexed_union (\<lambda>b. concat_aux (id_aux a) (Y b) b))
          (Y a)"
      proof (rule Sets_indexed_union_included)
        fix b
        have law:
            "equiv (concat_aux (id_aux a) (Y b) b)
              (intersect (prop_inj (a=b)) (Y b))"
          by (rule Rels_concat_id_l_aux)
        have to_intersection:
            "included (concat_aux (id_aux a) (Y b) b)
              (intersect (prop_inj (a=b)) (Y b))"
          using law Sets_equiv_Sets_included by blast
        have intersection_to_target:
            "included (intersect (prop_inj (a=b)) (Y b)) (Y a)"
        proof (rule Sets_prop_inj_included)
          assume "a=b"
          then show "included (Y b) (Y a)" by (simp add: Sets_included_refl)
        qed
        show "included (concat_aux (id_aux a) (Y b) b) (Y a)"
          by (rule Sets_included_trans[OF to_intersection intersection_to_target])
      qed
    next
      have target_to_intersection:
          "included (Y a) (intersect (prop_inj (a=a)) (Y a))"
        by (rule Sets_included_intersect)
          (simp_all add: Sets_included_prop_inj Sets_included_refl)
      have law:
          "equiv (concat_aux (id_aux a) (Y a) a)
            (intersect (prop_inj (a=a)) (Y a))"
        by (rule Rels_concat_id_l_aux)
      have intersection_to_term:
          "included (intersect (prop_inj (a=a)) (Y a))
            (concat_aux (id_aux a) (Y a) a)"
        using law Sets_equiv_Sets_included by blast
      have target_to_term:
          "included (Y a) (concat_aux (id_aux a) (Y a) a)"
        by (rule Sets_included_trans[OF target_to_intersection intersection_to_term])
      have term_to_union:
          "included (concat_aux (id_aux a) (Y a) a)
            (indexed_union (\<lambda>b. concat_aux (id_aux a) (Y b) b))"
        by (rule Sets_included_indexed_union)
      show "included (Y a)
          (indexed_union (\<lambda>b. concat_aux (id_aux a) (Y b) b))"
        by (rule Sets_included_trans[OF target_to_term term_to_union])
    qed
  qed
qed

end

locale lift_PRE_RELS_LeftId_Context =
  SETS_General_Properties full empty prop_inj complement intersect union
    indexed_intersect indexed_union equiv included Qaux Paux conj_aux imply_aux
    forall_aux exists_aux inj_aux derives_aux +
  ACCUM_LeftId app nil +
  PRE_RELS_LeftId concat_aux id_aux intersect prop_inj equiv
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't" and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('j \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('j \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and Qaux :: "('t \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('t \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't \<Rightarrow> bool"
    and prop_injX :: "bool \<Rightarrow> 'x"
    and intersectX :: "'x \<Rightarrow> 'x \<Rightarrow> 'x"
    and app :: "'i1 \<Rightarrow> 'i2 \<Rightarrow> 'i2"
    and nil :: 'i1
    and concat_aux :: "'x \<Rightarrow> 't \<Rightarrow> 'a \<Rightarrow> 't"
    and id_aux :: "'a \<Rightarrow> 'x" +
  assumes concat_prop_inj_first:
    "equiv (concat_aux (intersectX (prop_injX P) x) y a)
      (intersect (prop_inj P) (concat_aux x y a))"
begin

interpretation lift_PRE_RELS_LeftId: PRE_RELS_LeftId
  "\<lambda>X Y a i. general_union
    (\<lambda>z. \<exists>i1 i2. app i1 i2 = i \<and>
      z = intersect (prop_inj (app i1 i2 = i))
        (concat_aux (X i1) (Y i2) a))"
  "\<lambda>a i. intersectX (prop_injX (i=nil)) (id_aux a)"
  "Sets.lift_intersect intersect" "Sets.lift_prop_inj prop_inj"
  "Sets.lift_equiv equiv"
proof standard
  fix a b Y
  show "Sets.lift_equiv equiv
      (\<lambda>i. general_union
        (\<lambda>z. \<exists>i1 i2. app i1 i2 = i \<and>
          z = intersect (prop_inj (app i1 i2 = i))
            (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
              (Y i2) b)))
      (Sets.lift_intersect intersect (Sets.lift_prop_inj prop_inj (a=b)) Y)"
    unfolding Sets.lift_equiv_def Sets.lift_intersect_def Sets.lift_prop_inj_def
  proof
    fix i
    let ?target = "intersect (prop_inj (a=b)) (Y i)"
    show "equiv
        (general_union
          (\<lambda>z. \<exists>i1 i2. app i1 i2 = i \<and>
            z = intersect (prop_inj (app i1 i2 = i))
              (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
                (Y i2) b)))
        ?target"
      unfolding Sets_equiv_Sets_included
    proof (intro conjI)
      show "included
          (general_union
            (\<lambda>z. \<exists>i1 i2. app i1 i2 = i \<and>
              z = intersect (prop_inj (app i1 i2 = i))
                (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
                  (Y i2) b)))
          ?target"
      proof (rule Sets_general_union_included)
        fix z
        assume "\<exists>i1 i2. app i1 i2 = i \<and>
          z = intersect (prop_inj (app i1 i2 = i))
            (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
              (Y i2) b)"
        then obtain i1 i2 where app_eq: "app i1 i2=i"
          and z_def: "z = intersect (prop_inj (app i1 i2=i))
            (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
              (Y i2) b)" by blast
        show "included z ?target"
          unfolding z_def
        proof (rule Sets_prop_inj_included)
          assume app_eq': "app i1 i2=i"
          have transformed:
              "equiv
                (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
                  (Y i2) b)
                (intersect (prop_inj (i1=nil))
                  (concat_aux (id_aux a) (Y i2) b))"
            by (rule concat_prop_inj_first)
          have to_transformed:
              "included
                (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
                  (Y i2) b)
                (intersect (prop_inj (i1=nil))
                  (concat_aux (id_aux a) (Y i2) b))"
            using transformed Sets_equiv_Sets_included by blast
          have transformed_to_target:
              "included
                (intersect (prop_inj (i1=nil))
                  (concat_aux (id_aux a) (Y i2) b)) ?target"
          proof (rule Sets_prop_inj_included)
            assume i1_nil: "i1=nil"
            have i2_i: "i2=i"
              using app_eq' i1_nil Rels_app_nil_l_setoid[of i2] by simp
            have base_law:
                "equiv (concat_aux (id_aux a) (Y i2) b)
                  (intersect (prop_inj (a=b)) (Y i2))"
              by (rule Rels_concat_id_l_aux)
            have base_to_target:
                "included (concat_aux (id_aux a) (Y i2) b)
                  (intersect (prop_inj (a=b)) (Y i2))"
              using base_law Sets_equiv_Sets_included by blast
            show "included (concat_aux (id_aux a) (Y i2) b) ?target"
              using base_to_target i2_i by simp
          qed
          show "included
              (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
                (Y i2) b) ?target"
            by (rule Sets_included_trans[OF to_transformed transformed_to_target])
        qed
      qed
    next
      let ?chosen = "intersect (prop_inj (app nil i=i))
        (concat_aux (intersectX (prop_injX (nil=nil)) (id_aux a)) (Y i) b)"
      have chosen_member:
          "(\<lambda>z. \<exists>i1 i2. app i1 i2 = i \<and>
            z = intersect (prop_inj (app i1 i2=i))
              (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
                (Y i2) b)) ?chosen"
        using Rels_app_nil_l_setoid[of i] by blast
      have target_to_base:
          "included ?target (concat_aux (id_aux a) (Y i) b)"
      proof -
        have law: "equiv (concat_aux (id_aux a) (Y i) b) ?target"
          by (rule Rels_concat_id_l_aux)
        show ?thesis using law Sets_equiv_Sets_included by blast
      qed
      have target_to_nil_intersection:
          "included ?target
            (intersect (prop_inj (nil=nil))
              (concat_aux (id_aux a) (Y i) b))"
        by (rule Sets_included_intersect)
          (simp_all add: Sets_included_prop_inj target_to_base)
      have transformed:
          "equiv
            (concat_aux (intersectX (prop_injX (nil=nil)) (id_aux a))
              (Y i) b)
            (intersect (prop_inj (nil=nil))
              (concat_aux (id_aux a) (Y i) b))"
        by (rule concat_prop_inj_first)
      have target_to_lifted_concat:
          "included ?target
            (concat_aux (intersectX (prop_injX (nil=nil)) (id_aux a))
              (Y i) b)"
      proof -
        have reverse:
            "included
              (intersect (prop_inj (nil=nil))
                (concat_aux (id_aux a) (Y i) b))
              (concat_aux (intersectX (prop_injX (nil=nil)) (id_aux a))
                (Y i) b)"
          using transformed Sets_equiv_Sets_included by blast
        show ?thesis
          by (rule Sets_included_trans[OF target_to_nil_intersection reverse])
      qed
      have target_to_chosen: "included ?target ?chosen"
      proof (rule Sets_included_intersect)
        show "included ?target (prop_inj (app nil i=i))"
          by (rule Sets_included_prop_inj) (rule Rels_app_nil_l_setoid)
        show "included ?target
            (concat_aux (intersectX (prop_injX (nil=nil)) (id_aux a))
              (Y i) b)"
          by (rule target_to_lifted_concat)
      qed
      have chosen_to_union:
          "included ?chosen
            (general_union
              (\<lambda>z. \<exists>i1 i2. app i1 i2 = i \<and>
                z = intersect (prop_inj (app i1 i2=i))
                  (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
                    (Y i2) b)))"
        by (rule Sets_included_general_union
            [where X="\<lambda>z. \<exists>i1 i2. app i1 i2 = i \<and>
              z = intersect (prop_inj (app i1 i2=i))
                (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
                  (Y i2) b)" and x="?chosen"];
            rule chosen_member)
      show "included ?target
          (general_union
            (\<lambda>z. \<exists>i1 i2. app i1 i2 = i \<and>
              z = intersect (prop_inj (app i1 i2=i))
                (concat_aux (intersectX (prop_injX (i1=nil)) (id_aux a))
                  (Y i2) b)))"
        by (rule Sets_included_trans[OF target_to_chosen chosen_to_union])
    qed
  qed
qed

end

locale lift_PRE_RELS_RightId_Context =
  SETS_General_Properties fullX emptyX prop_injX complementX intersectX unionX
    indexed_intersectX indexed_unionX equivX includedX QauxX PauxX conj_auxX
    imply_auxX forall_auxX exists_auxX inj_auxX derives_auxX +
  ACCUM_RightId app nil +
  PRE_RELS_RightId concat_aux id_aux indexed_unionX equivX
  for fullX :: 'x and emptyX :: 'x and prop_injX :: "bool \<Rightarrow> 'x"
    and complementX :: "'x \<Rightarrow> 'x"
    and intersectX :: "'x \<Rightarrow> 'x \<Rightarrow> 'x"
    and unionX :: "'x \<Rightarrow> 'x \<Rightarrow> 'x"
    and indexed_intersectX :: "('a \<Rightarrow> 'x) \<Rightarrow> 'x"
    and indexed_unionX :: "('a \<Rightarrow> 'x) \<Rightarrow> 'x"
    and equivX :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and includedX :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and QauxX :: "('x \<Rightarrow> bool) \<Rightarrow> 'auxX"
    and PauxX :: "('x \<Rightarrow> 'x) \<Rightarrow> 'auxX"
    and conj_auxX :: "'auxX \<Rightarrow> 'auxX \<Rightarrow> 'auxX"
    and imply_auxX :: "'auxX \<Rightarrow> 'auxX \<Rightarrow> 'auxX"
    and forall_auxX :: "'auxX \<Rightarrow> 'x"
    and exists_auxX :: "'auxX \<Rightarrow> 'x"
    and inj_auxX :: "'x \<Rightarrow> 'auxX"
    and derives_auxX :: "'auxX \<Rightarrow> 'auxX \<Rightarrow> 'x \<Rightarrow> bool"
    and prop_injY :: "bool \<Rightarrow> 'y"
    and intersectY :: "'y \<Rightarrow> 'y \<Rightarrow> 'y"
    and app :: "'i1 \<Rightarrow> 'i2 \<Rightarrow> 'i1"
    and nil :: 'i2
    and concat_aux :: "'x \<Rightarrow> 'y \<Rightarrow> 'a \<Rightarrow> 'x"
    and id_aux :: "'a \<Rightarrow> 'y" +
  assumes concat_prop_inj_second:
    "equivX (concat_aux x (intersectY (prop_injY P) y) a)
      (intersectX (prop_injX P) (concat_aux x y a))"
begin

abbreviation general_unionX where
  "general_unionX \<equiv> Sets.general_union QauxX PauxX conj_auxX exists_auxX"

interpretation lift_PRE_RELS_RightId: PRE_RELS_RightId
  "\<lambda>X Y a i. Sets.general_union QauxX PauxX conj_auxX exists_auxX
    (\<lambda>z. \<exists>i1 i2. app i1 i2=i \<and>
      z=intersectX (prop_injX (app i1 i2=i))
        (concat_aux (X i1) (Y i2) a))"
  "\<lambda>a i. intersectY (prop_injY (i=nil)) (id_aux a)"
  "Sets.lift_indexed_union indexed_unionX" "Sets.lift_equiv equivX"
proof standard
  fix X
  show "Sets.lift_equiv equivX
      (Sets.lift_indexed_union indexed_unionX
        (\<lambda>a i. Sets.general_union QauxX PauxX conj_auxX exists_auxX
          (\<lambda>z. \<exists>i1 i2. app i1 i2=i \<and>
            z=intersectX (prop_injX (app i1 i2=i))
              (concat_aux (X i1)
                (intersectY (prop_injY (i2=nil)) (id_aux a)) a)))) X"
    unfolding Sets.lift_equiv_def Sets.lift_indexed_union_def
  proof
    fix i
    let ?base_union = "indexed_unionX (\<lambda>a. concat_aux (X i) (id_aux a) a)"
    let ?lifted =
      "indexed_unionX
        (\<lambda>a. general_unionX
          (\<lambda>z. \<exists>i1 i2. app i1 i2=i \<and>
            z=intersectX (prop_injX (app i1 i2=i))
              (concat_aux (X i1)
                (intersectY (prop_injY (i2=nil)) (id_aux a)) a)))"
    have base_law: "equivX ?base_union (X i)"
      by (rule Rels_concat_id_r_aux)
    show "equivX ?lifted (X i)"
      unfolding Sets_equiv_Sets_included
    proof (intro conjI)
      show "includedX ?lifted (X i)"
      proof (rule Sets_indexed_union_included)
        fix a
        show "includedX
            (general_unionX
              (\<lambda>z. \<exists>i1 i2. app i1 i2=i \<and>
                z=intersectX (prop_injX (app i1 i2=i))
                  (concat_aux (X i1)
                    (intersectY (prop_injY (i2=nil)) (id_aux a)) a)))
            (X i)"
        proof (rule Sets_general_union_included)
          fix z
          assume "\<exists>i1 i2. app i1 i2=i \<and>
            z=intersectX (prop_injX (app i1 i2=i))
              (concat_aux (X i1)
                (intersectY (prop_injY (i2=nil)) (id_aux a)) a)"
          then obtain i1 i2 where app_eq: "app i1 i2=i"
            and z_def: "z=intersectX (prop_injX (app i1 i2=i))
              (concat_aux (X i1)
                (intersectY (prop_injY (i2=nil)) (id_aux a)) a)" by blast
          show "includedX z (X i)"
            unfolding z_def
          proof (rule Sets_prop_inj_included)
            assume app_eq': "app i1 i2=i"
            have transformed:
                "equivX
                  (concat_aux (X i1)
                    (intersectY (prop_injY (i2=nil)) (id_aux a)) a)
                  (intersectX (prop_injX (i2=nil))
                    (concat_aux (X i1) (id_aux a) a))"
              by (rule concat_prop_inj_second)
            have to_transformed:
                "includedX
                  (concat_aux (X i1)
                    (intersectY (prop_injY (i2=nil)) (id_aux a)) a)
                  (intersectX (prop_injX (i2=nil))
                    (concat_aux (X i1) (id_aux a) a))"
              using transformed Sets_equiv_Sets_included by blast
            have transformed_to_target:
                "includedX
                  (intersectX (prop_injX (i2=nil))
                    (concat_aux (X i1) (id_aux a) a)) (X i)"
            proof (rule Sets_prop_inj_included)
              assume i2_nil: "i2=nil"
              have i1_i: "i1=i"
                using app_eq' i2_nil Rels_app_nil_r_setoid[of i1] by simp
              have term_to_union:
                  "includedX (concat_aux (X i1) (id_aux a) a)
                    (indexed_unionX (\<lambda>a. concat_aux (X i1) (id_aux a) a))"
                by (rule Sets_included_indexed_union)
              have law_i1:
                  "equivX
                    (indexed_unionX (\<lambda>a. concat_aux (X i1) (id_aux a) a))
                    (X i1)"
                by (rule Rels_concat_id_r_aux)
              have union_to_value:
                  "includedX
                    (indexed_unionX (\<lambda>a. concat_aux (X i1) (id_aux a) a))
                    (X i1)"
                using law_i1 Sets_equiv_Sets_included by blast
              have term_to_value: "includedX (concat_aux (X i1) (id_aux a) a) (X i1)"
                by (rule Sets_included_trans[OF term_to_union union_to_value])
              show "includedX (concat_aux (X i1) (id_aux a) a) (X i)"
                using term_to_value i1_i by simp
            qed
            show "includedX
                (concat_aux (X i1)
                  (intersectY (prop_injY (i2=nil)) (id_aux a)) a) (X i)"
              by (rule Sets_included_trans[OF to_transformed transformed_to_target])
          qed
        qed
      qed
    next
      have value_to_base: "includedX (X i) ?base_union"
        using base_law Sets_equiv_Sets_included by blast
      have base_to_lifted: "includedX ?base_union ?lifted"
      proof (rule Sets_indexed_union_mono[proper_rule]; intro allI)
        fix a
        let ?chosen = "intersectX (prop_injX (app i nil=i))
          (concat_aux (X i) (intersectY (prop_injY (nil=nil)) (id_aux a)) a)"
        have member:
            "(\<lambda>z. \<exists>i1 i2. app i1 i2=i \<and>
              z=intersectX (prop_injX (app i1 i2=i))
                (concat_aux (X i1)
                  (intersectY (prop_injY (i2=nil)) (id_aux a)) a)) ?chosen"
          using Rels_app_nil_r_setoid[of i] by blast
        have base_to_inner:
            "includedX (concat_aux (X i) (id_aux a) a)
              (concat_aux (X i)
                (intersectY (prop_injY (nil=nil)) (id_aux a)) a)"
        proof -
          have to_intersection:
              "includedX (concat_aux (X i) (id_aux a) a)
                (intersectX (prop_injX (nil=nil))
                  (concat_aux (X i) (id_aux a) a))"
            by (rule Sets_included_intersect)
              (simp_all add: Sets_included_prop_inj Sets_included_refl)
          have transformed:
              "equivX
                (concat_aux (X i)
                  (intersectY (prop_injY (nil=nil)) (id_aux a)) a)
                (intersectX (prop_injX (nil=nil))
                  (concat_aux (X i) (id_aux a) a))"
            by (rule concat_prop_inj_second)
          have reverse:
              "includedX
                (intersectX (prop_injX (nil=nil))
                  (concat_aux (X i) (id_aux a) a))
                (concat_aux (X i)
                  (intersectY (prop_injY (nil=nil)) (id_aux a)) a)"
            using transformed Sets_equiv_Sets_included by blast
          show ?thesis by (rule Sets_included_trans[OF to_intersection reverse])
        qed
        have base_to_chosen: "includedX (concat_aux (X i) (id_aux a) a) ?chosen"
        proof (rule Sets_included_intersect)
          show "includedX (concat_aux (X i) (id_aux a) a) (prop_injX (app i nil=i))"
            by (rule Sets_included_prop_inj) (rule Rels_app_nil_r_setoid)
          show "includedX (concat_aux (X i) (id_aux a) a)
              (concat_aux (X i) (intersectY (prop_injY (nil=nil)) (id_aux a)) a)"
            by (rule base_to_inner)
        qed
        have chosen_to_general:
            "includedX ?chosen
              (general_unionX
                (\<lambda>z. \<exists>i1 i2. app i1 i2=i \<and>
                  z=intersectX (prop_injX (app i1 i2=i))
                    (concat_aux (X i1)
                      (intersectY (prop_injY (i2=nil)) (id_aux a)) a)))"
          by (rule Sets_included_general_union
              [where X="\<lambda>z. \<exists>i1 i2. app i1 i2=i \<and>
                z=intersectX (prop_injX (app i1 i2=i))
                  (concat_aux (X i1)
                    (intersectY (prop_injY (i2=nil)) (id_aux a)) a)"
                and x="?chosen"];
              rule member)
        show "includedX (concat_aux (X i) (id_aux a) a)
            (general_unionX
              (\<lambda>z. \<exists>i1 i2. app i1 i2=i \<and>
                z=intersectX (prop_injX (app i1 i2=i))
                  (concat_aux (X i1)
                    (intersectY (prop_injY (i2=nil)) (id_aux a)) a)))"
          by (rule Sets_included_trans[OF base_to_chosen chosen_to_general])
      qed
      show "includedX (X i) ?lifted"
        by (rule Sets_included_trans[OF value_to_base base_to_lifted])
    qed
  qed
qed

end

locale Derived_RELS_TestSpec_Context = Rels_ID_Context full empty prop_inj complement
    intersect union indexed_intersect indexed_union equiv included id_aux +
  SETS_Properties full empty prop_inj complement intersect union indexed_intersect
    indexed_union equiv included Qaux Paux conj_aux imply_aux forall_aux
    exists_aux inj_aux derives_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't" and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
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
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't \<Rightarrow> bool"
    and id_aux :: "'a \<Rightarrow> 't" +
  assumes base_equiv_refl: "equiv x x"
begin

interpretation Derived_RELS_TestSpec: RELS_TestSpec
  "\<lambda>P. Sets.filter1 prop_inj intersect P id_aux" id_aux
  "Sets.test1 prop_inj" "Sets.lift_intersect intersect" "Sets.lift_equiv equiv"
proof standard
  fix P
  show "Sets.lift_equiv equiv
      (Sets.filter1 prop_inj intersect P id_aux)
      (Sets.lift_intersect intersect (Sets.test1 prop_inj P) id_aux)"
    by (simp add: Sets.lift_equiv_def Sets.filter1_def Sets.lift_intersect_def Sets.test1_def
        base_equiv_refl)
qed

lemma Rels_test_congr:
  "Proper ((\<lambda>x y. \<forall>a. x a \<longleftrightarrow> y a) \<Rightarrow>\<^sub>r (Sets.lift_equiv equiv))
    (\<lambda>P. Sets.filter1 prop_inj intersect P id_aux)"
  by (auto simp: Proper_def respectful_def Sets.lift_equiv_def Sets.filter1_def intro: Sets_equiv_refl)

lemma Rels_test_empty:
  "Sets.lift_equiv equiv
    (Sets.filter1 prop_inj intersect (\<lambda>_. False) id_aux)
    (Sets.lift_empty empty)"
  unfolding Sets.lift_equiv_def Sets.filter1_def Sets.lift_empty_def
proof
  fix a
  have p: "equiv (prop_inj False) empty" by (rule Sets_prop_inj_empty)
  have step: "equiv (intersect (prop_inj False) (id_aux a))
      (intersect empty (id_aux a))"
    by (rule Sets_intersect_congr[proper_rule, OF p Sets_equiv_refl])
  show "equiv (intersect (prop_inj False) (id_aux a)) empty"
    by (rule Sets_equiv_trans[OF step Sets_intersect_empty_l])
qed

lemma Rels_test_is_empty:
  assumes x: "\<forall>a. x a = False"
  shows "Sets.lift_equiv equiv (Sets.filter1 prop_inj intersect x id_aux)
    (Sets.lift_empty empty)"
  unfolding Sets.lift_equiv_def Sets.filter1_def Sets.lift_empty_def
proof
  fix a
  have point: "x a = False" using x by blast
  have second: "equiv (intersect (prop_inj False) (id_aux a)) empty"
    using Rels_test_empty by (simp add: Sets.lift_equiv_def Sets.filter1_def Sets.lift_empty_def)
  show "equiv (intersect (prop_inj (x a)) (id_aux a)) empty"
    by (simp add: point second)
qed

lemma Rels_test_full:
  "Sets.lift_equiv equiv
    (Sets.filter1 prop_inj intersect (\<lambda>_. True) id_aux) id_aux"
  unfolding Sets.lift_equiv_def Sets.filter1_def
proof
  fix a
  have p: "equiv (prop_inj True) full" by (rule Sets_prop_inj_full)
  have step: "equiv (intersect (prop_inj True) (id_aux a))
      (intersect full (id_aux a))"
    by (rule Sets_intersect_congr[proper_rule, OF p Sets_equiv_refl])
  show "equiv (intersect (prop_inj True) (id_aux a)) (id_aux a)"
    by (rule Sets_equiv_trans[OF step Sets_intersect_full_l])
qed

lemma Rels_test_is_id:
  assumes x: "\<forall>a. x a = True"
  shows "Sets.lift_equiv equiv
    (Sets.filter1 prop_inj intersect x id_aux) id_aux"
  unfolding Sets.lift_equiv_def Sets.filter1_def
proof
  fix a
  have point: "x a = True" using x by blast
  have second: "equiv (intersect (prop_inj True) (id_aux a)) (id_aux a)"
    using Rels_test_full by (simp add: Sets.lift_equiv_def Sets.filter1_def)
  show "equiv (intersect (prop_inj (x a)) (id_aux a)) (id_aux a)"
    by (simp add: point second)
qed

end

locale RELS_Closure =
  Rels.RELS concat + Rels.RELS_ID id
  for concat :: "'x \<Rightarrow> 'x \<Rightarrow> 'x"
    and id :: 'x
    and indexed_union :: "(nat \<Rightarrow> 'x) \<Rightarrow> 'x"
    and equiv :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and included :: "'x \<Rightarrow> 'x \<Rightarrow> bool" +
  assumes equiv_refl: "equiv x x"
    and equiv_sym: "equiv x y \<Longrightarrow> equiv y x"
    and equiv_trans: "equiv x y \<Longrightarrow> equiv y z \<Longrightarrow> equiv x z"
    and concat_assoc: "equiv (concat (concat x y) z) (concat x (concat y z))"
    and concat_id_l: "equiv (concat id x) x"
    and concat_id_r: "equiv (concat x id) x"
    and concat_congr_l: "equiv a b \<Longrightarrow> equiv (concat x a) (concat x b)"
    and concat_congr_r: "equiv a b \<Longrightarrow> equiv (concat a x) (concat b x)"
    and included_indexed_union: "included (X n) (indexed_union X)"
    and indexed_union_included:
      "(\<And>n. included (X n) y) \<Longrightarrow> included (indexed_union X) y"
    and indexed_union_congr: "(\<And>n. equiv (X n) (Y n)) \<Longrightarrow> equiv (indexed_union X) (indexed_union Y)"
    and concat_indexed_union_r:
      "equiv (concat (indexed_union X) y) (indexed_union (\<lambda>n. concat (X n) y))"
    and concat_indexed_union_l:
      "equiv (concat x (indexed_union Y)) (indexed_union (\<lambda>n. concat x (Y n)))"
    and equiv_included: "equiv x y \<Longrightarrow> included x y"
    and included_trans: "included x y \<Longrightarrow> included y z \<Longrightarrow> included x z"
begin

fun nsteps :: "'x \<Rightarrow> nat \<Rightarrow> 'x" where
  "nsteps x 0 = id"
| "nsteps x (Suc n) = concat x (nsteps x n)"

definition clos_refl_trans :: "'x \<Rightarrow> 'x" where
  "clos_refl_trans x = indexed_union (nsteps x)"

lemma nsteps_n_m:
  "equiv (concat (nsteps x n) (nsteps x m)) (nsteps x (n + m))"
proof (induction n)
  case 0
  then show ?case by (simp add: concat_id_l)
next
  case (Suc n)
  have first:
    "equiv (concat (concat x (nsteps x n)) (nsteps x m))
      (concat x (concat (nsteps x n) (nsteps x m)))"
    by (rule concat_assoc)
  have second:
    "equiv (concat x (concat (nsteps x n) (nsteps x m)))
      (concat x (nsteps x (n + m)))"
    by (rule concat_congr_l[OF Suc.IH])
  show ?case using equiv_trans[OF first second] by simp
qed

fun nsteps' :: "'x \<Rightarrow> nat \<Rightarrow> 'x" where
  "nsteps' x 0 = id"
| "nsteps' x (Suc n) = concat (nsteps' x n) x"

lemma nsteps_suc_right:
  "equiv (nsteps x (Suc n)) (concat (nsteps x n) x)"
proof -
  have left:
    "equiv (concat (nsteps x n) (nsteps x 1)) (nsteps x (n + 1))"
    by (rule nsteps_n_m)
  have simplify_left:
    "equiv (concat (nsteps x n) (nsteps x 1)) (concat (nsteps x n) x)"
  proof -
    have one: "equiv (nsteps x 1) x"
      by (simp add: concat_id_r)
    show ?thesis by (rule concat_congr_l[OF one])
  qed
  have arithmetic: "n + 1 = Suc n" by simp
  have target: "equiv (concat (nsteps x n) x) (nsteps x (Suc n))"
    using equiv_trans[OF equiv_sym[OF simplify_left] left] arithmetic by simp
  show ?thesis by (rule equiv_sym[OF target])
qed

lemma nsteps_nsteps': "equiv (nsteps x n) (nsteps' x n)"
proof (induction n)
  case 0
  then show ?case by (simp add: equiv_refl)
next
  case (Suc n)
  have right:
    "equiv (concat (nsteps x n) x) (concat (nsteps' x n) x)"
    by (rule concat_congr_r[OF Suc.IH])
  have combined:
    "equiv (nsteps x (Suc n)) (concat (nsteps' x n) x)"
    by (rule equiv_trans[OF nsteps_suc_right right])
  show ?case by (simp only: nsteps'.simps; rule combined)
qed

lemma nsteps_nsteps'_indexed_union:
  "equiv (indexed_union (nsteps x)) (indexed_union (nsteps' x))"
  by (rule indexed_union_congr[OF nsteps_nsteps'])

lemma nsteps_rt: "included (nsteps x n) (clos_refl_trans x)"
  unfolding clos_refl_trans_def by (rule included_indexed_union)

lemma nsteps'_rt: "included (nsteps' x n) (clos_refl_trans x)"
proof -
  have to_steps: "included (nsteps' x n) (nsteps x n)"
    by (rule equiv_included[OF equiv_sym[OF nsteps_nsteps']])
  show ?thesis by (rule included_trans[OF to_steps nsteps_rt])
qed

lemma rt_trans:
  "included (concat (clos_refl_trans x) (clos_refl_trans x)) (clos_refl_trans x)"
proof -
  let ?R = "clos_refl_trans x"
  have outer:
    "equiv (concat ?R ?R)
      (indexed_union (\<lambda>n. indexed_union (\<lambda>m. concat (nsteps x n) (nsteps x m))))"
  proof -
    have first:
      "equiv (concat ?R ?R) (indexed_union (\<lambda>n. concat (nsteps x n) ?R))"
      unfolding clos_refl_trans_def by (rule concat_indexed_union_r)
    have each:
      "\<And>n. equiv (concat (nsteps x n) ?R)
        (indexed_union (\<lambda>m. concat (nsteps x n) (nsteps x m)))"
      unfolding clos_refl_trans_def by (rule concat_indexed_union_l)
    have second:
      "equiv (indexed_union (\<lambda>n. concat (nsteps x n) ?R))
        (indexed_union (\<lambda>n. indexed_union (\<lambda>m. concat (nsteps x n) (nsteps x m))))"
      by (rule indexed_union_congr[OF each])
    show ?thesis by (rule equiv_trans[OF first second])
  qed
  have core:
    "included (indexed_union (\<lambda>n. indexed_union (\<lambda>m. concat (nsteps x n) (nsteps x m)))) ?R"
  proof (rule indexed_union_included)
    fix n
    show "included (indexed_union (\<lambda>m. concat (nsteps x n) (nsteps x m))) ?R"
    proof (rule indexed_union_included)
      fix m
      have eq: "equiv (concat (nsteps x n) (nsteps x m)) (nsteps x (n + m))"
        by (rule nsteps_n_m)
      show "included (concat (nsteps x n) (nsteps x m)) ?R"
        by (rule included_trans[OF equiv_included[OF eq] nsteps_rt])
    qed
  qed
  show ?thesis by (rule included_trans[OF equiv_included[OF outer] core])
qed

lemma rt_trans_1n:
  "included (concat x (clos_refl_trans x)) (clos_refl_trans x)"
proof -
  have dist:
    "equiv (concat x (clos_refl_trans x))
      (indexed_union (\<lambda>m. concat x (nsteps x m)))"
    unfolding clos_refl_trans_def by (rule concat_indexed_union_l)
  have core: "included (indexed_union (\<lambda>m. concat x (nsteps x m))) (clos_refl_trans x)"
  proof (rule indexed_union_included)
    fix m
    have eq: "equiv (concat x (nsteps x m)) (nsteps x (Suc m))"
      by (simp only: nsteps.simps; rule equiv_refl)
    show "included (concat x (nsteps x m)) (clos_refl_trans x)"
      by (rule included_trans[OF equiv_included[OF eq] nsteps_rt])
  qed
  show ?thesis by (rule included_trans[OF equiv_included[OF dist] core])
qed

lemma rt_trans_n1:
  "included (concat (clos_refl_trans x) x) (clos_refl_trans x)"
proof -
  have dist:
    "equiv (concat (clos_refl_trans x) x)
      (indexed_union (\<lambda>n. concat (nsteps x n) x))"
    unfolding clos_refl_trans_def by (rule concat_indexed_union_r)
  have core: "included (indexed_union (\<lambda>n. concat (nsteps x n) x)) (clos_refl_trans x)"
  proof (rule indexed_union_included)
    fix n
    show "included (concat (nsteps x n) x) (clos_refl_trans x)"
      by (rule included_trans[OF equiv_included[OF equiv_sym[OF nsteps_suc_right]] nsteps_rt])
  qed
  show ?thesis by (rule included_trans[OF equiv_included[OF dist] core])
qed

end

lemma rt2_refl_ins: "rtranclp R x x"
  by (rule rtranclp.rtrancl_refl)

lemma rt2_trans_ins:
  "rtranclp R x y \<Longrightarrow> rtranclp R y z \<Longrightarrow> rtranclp R x z"
  by (rule rtranclp_trans)

text \<open>
  The one-witness tactic notation has a concrete HOL binary-relation view.
  This interpretation proves that the abstract source closure is exactly
  @{const rtranclp}; the accumulator-aware view below is deliberately kept
  separate.
\<close>

definition binary_concat ::
  "('s \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow>
   ('s \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow>
   's \<Rightarrow> 's \<Rightarrow> bool" where
  "binary_concat R S a c \<longleftrightarrow> (\<exists>b. R a b \<and> S b c)"

definition binary_indexed_union ::
  "(nat \<Rightarrow> 's \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow>
   's \<Rightarrow> 's \<Rightarrow> bool" where
  "binary_indexed_union X a b \<longleftrightarrow> (\<exists>n. X n a b)"

definition binary_included ::
  "('s \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow>
   ('s \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> bool" where
  "binary_included R S \<longleftrightarrow> (\<forall>a b. R a b \<longrightarrow> S a b)"

interpretation Binary_RELS_Closure: RELS_Closure
  binary_concat "(=)" binary_indexed_union "(=)" binary_included
  by standard (auto simp: binary_concat_def binary_indexed_union_def
      binary_included_def fun_eq_iff)

lemma binary_nsteps_relpowp:
  "Binary_RELS_Closure.nsteps R n a b \<longleftrightarrow> (R ^^ n) a b"
proof (induction n arbitrary: a b)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof
    assume step:
      "Binary_RELS_Closure.nsteps R (Suc n) a b"
    then obtain middle where left: "R a middle"
      and right: "Binary_RELS_Closure.nsteps R n middle b"
      by (auto simp only: Binary_RELS_Closure.nsteps.simps binary_concat_def)
    have right': "(R ^^ n) middle b"
      by (rule Suc.IH[THEN iffD1, OF right])
    show "(R ^^ Suc n) a b"
      by (rule relpowp_Suc_I2[OF left right'])
  next
    assume step: "(R ^^ Suc n) a b"
    from relpowp_Suc_D2[OF step]
    obtain middle where left: "R a middle" and right: "(R ^^ n) middle b"
      by blast
    have "Binary_RELS_Closure.nsteps R n middle b"
      by (rule Suc.IH[THEN iffD2, OF right])
    with left show "Binary_RELS_Closure.nsteps R (Suc n) a b"
      by (auto simp only: Binary_RELS_Closure.nsteps.simps binary_concat_def)
  qed
qed

lemma binary_clos_refl_trans_rtranclp:
  "Binary_RELS_Closure.clos_refl_trans R a b \<longleftrightarrow> rtranclp R a b"
  by (simp add: Binary_RELS_Closure.clos_refl_trans_def
      binary_indexed_union_def binary_nsteps_relpowp rtranclp_power)

lemma binary_rt_trans:
  assumes "rtranclp R a b" "rtranclp R b c"
  shows "rtranclp R a c"
proof -
  have left: "Binary_RELS_Closure.clos_refl_trans R a b"
    by (rule binary_clos_refl_trans_rtranclp[THEN iffD2, OF assms(1)])
  have right: "Binary_RELS_Closure.clos_refl_trans R b c"
    by (rule binary_clos_refl_trans_rtranclp[THEN iffD2, OF assms(2)])
  have joined:
    "binary_concat (Binary_RELS_Closure.clos_refl_trans R)
      (Binary_RELS_Closure.clos_refl_trans R) a c"
    using left right by (auto simp: binary_concat_def)
  have inclusion:
    "binary_included
      (binary_concat (Binary_RELS_Closure.clos_refl_trans R)
        (Binary_RELS_Closure.clos_refl_trans R))
      (Binary_RELS_Closure.clos_refl_trans R)"
    by (rule Binary_RELS_Closure.rt_trans)
  have "Binary_RELS_Closure.clos_refl_trans R a c"
    using inclusion joined
    by (auto simp: binary_included_def)
  then show ?thesis
    by (rule binary_clos_refl_trans_rtranclp[THEN iffD1])
qed

lemma binary_rt_trans_1n:
  assumes "R a b" "rtranclp R b c"
  shows "rtranclp R a c"
proof -
  have right: "Binary_RELS_Closure.clos_refl_trans R b c"
    by (rule binary_clos_refl_trans_rtranclp[THEN iffD2, OF assms(2)])
  have joined:
    "binary_concat R (Binary_RELS_Closure.clos_refl_trans R) a c"
    using assms(1) right by (auto simp: binary_concat_def)
  have inclusion:
    "binary_included
      (binary_concat R (Binary_RELS_Closure.clos_refl_trans R))
      (Binary_RELS_Closure.clos_refl_trans R)"
    by (rule Binary_RELS_Closure.rt_trans_1n)
  have "Binary_RELS_Closure.clos_refl_trans R a c"
    using inclusion joined
    by (auto simp: binary_included_def)
  then show ?thesis
    by (rule binary_clos_refl_trans_rtranclp[THEN iffD1])
qed

lemma binary_rt_trans_n1:
  assumes "rtranclp R a b" "R b c"
  shows "rtranclp R a c"
proof -
  have left: "Binary_RELS_Closure.clos_refl_trans R a b"
    by (rule binary_clos_refl_trans_rtranclp[THEN iffD2, OF assms(1)])
  have joined:
    "binary_concat (Binary_RELS_Closure.clos_refl_trans R) R a c"
    using left assms(2) by (auto simp: binary_concat_def)
  have inclusion:
    "binary_included
      (binary_concat (Binary_RELS_Closure.clos_refl_trans R) R)
      (Binary_RELS_Closure.clos_refl_trans R)"
    by (rule Binary_RELS_Closure.rt_trans_n1)
  have "Binary_RELS_Closure.clos_refl_trans R a c"
    using inclusion joined
    by (auto simp: binary_included_def)
  then show ?thesis
    by (rule binary_clos_refl_trans_rtranclp[THEN iffD1])
qed

method transitivity_nn for x =
  (rule binary_rt_trans[where b=x])
method etransitivity_nn =
  (rule binary_rt_trans)

method transitivity_1n for x =
  (rule binary_rt_trans_1n[where b=x])
method etransitivity_1n =
  (rule binary_rt_trans_1n)

method transitivity_n1 for x =
  (rule binary_rt_trans_n1[where b=x])
method etransitivity_n1 =
  (rule binary_rt_trans_n1)

named_theorems accumulated_transitivity_nn_rules
named_theorems accumulated_transitivity_1n_rules
named_theorems accumulated_transitivity_n1_rules

locale RELS_Closure_Observation =
  RELS_Closure concat id indexed_union equiv included
  for concat :: "'rel \<Rightarrow> 'rel \<Rightarrow> 'rel"
    and id :: 'rel
    and indexed_union :: "(nat \<Rightarrow> 'rel) \<Rightarrow> 'rel"
    and equiv :: "'rel \<Rightarrow> 'rel \<Rightarrow> bool"
    and included :: "'rel \<Rightarrow> 'rel \<Rightarrow> bool" +
  fixes observe ::
      "'rel \<Rightarrow> 'state \<Rightarrow> 'acc \<Rightarrow> 'state \<Rightarrow> bool"
    and app :: "'acc \<Rightarrow> 'acc \<Rightarrow> 'acc"
  assumes observe_included:
      "included X Y \<Longrightarrow> observe X source trace target \<Longrightarrow>
        observe Y source trace target"
    and observe_concat:
      "observe (concat X Y) source trace target \<longleftrightarrow>
        (\<exists>middle left_trace right_trace.
          app left_trace right_trace = trace \<and>
          observe X source left_trace middle \<and>
          observe Y middle right_trace target)"
begin

lemma observed_rt_trans_nn [accumulated_transitivity_nn_rules]:
  fixes middle source target :: 'state
    and left_trace right_trace trace :: 'acc
    and step :: 'rel
  assumes trace_split: "app left_trace right_trace = trace"
    and left: "observe (clos_refl_trans step) source left_trace middle"
    and right: "observe (clos_refl_trans step) middle right_trace target"
  shows "observe (clos_refl_trans step) source trace target"
proof (rule observe_included[OF rt_trans])
  show "observe (concat (clos_refl_trans step) (clos_refl_trans step))
      source trace target"
    using assms by (auto simp only: observe_concat)
qed

lemma observed_rt_trans_1n [accumulated_transitivity_1n_rules]:
  fixes middle source target :: 'state
    and left_trace right_trace trace :: 'acc
    and step :: 'rel
  assumes trace_split: "app left_trace right_trace = trace"
    and left: "observe step source left_trace middle"
    and right: "observe (clos_refl_trans step) middle right_trace target"
  shows "observe (clos_refl_trans step) source trace target"
proof (rule observe_included[OF rt_trans_1n])
  show "observe (concat step (clos_refl_trans step)) source trace target"
    using assms by (auto simp only: observe_concat)
qed

lemma observed_rt_trans_n1 [accumulated_transitivity_n1_rules]:
  fixes middle source target :: 'state
    and left_trace right_trace trace :: 'acc
    and step :: 'rel
  assumes trace_split: "app left_trace right_trace = trace"
    and left: "observe (clos_refl_trans step) source left_trace middle"
    and right: "observe step middle right_trace target"
  shows "observe (clos_refl_trans step) source trace target"
proof (rule observe_included[OF rt_trans_n1])
  show "observe (concat (clos_refl_trans step) step) source trace target"
    using assms by (auto simp only: observe_concat)
qed

method transitivity_nn_three for x :: 'state and y1 :: 'acc and y2 :: 'acc =
  (rule observed_rt_trans_nn
    [where middle=x and left_trace=y1 and right_trace=y2])
method etransitivity_nn =
  (rule binary_rt_trans | rule observed_rt_trans_nn)

method transitivity_1n_three for x :: 'state and y1 :: 'acc and y2 :: 'acc =
  (rule observed_rt_trans_1n
    [where middle=x and left_trace=y1 and right_trace=y2])
method etransitivity_1n =
  (rule binary_rt_trans_1n | rule observed_rt_trans_1n)

method transitivity_n1_three for x :: 'state and y1 :: 'acc and y2 :: 'acc =
  (rule observed_rt_trans_n1
    [where middle=x and left_trace=y1 and right_trace=y2])
method etransitivity_n1 =
  (rule binary_rt_trans_n1 | rule observed_rt_trans_n1)

end

definition destruct_into_unnames_pred :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "destruct_into_unnames_pred a b \<longleftrightarrow> True"

definition trace_concat ::
  "('acc \<Rightarrow> 'acc \<Rightarrow> 'acc) \<Rightarrow>
   ('state \<Rightarrow> 'acc \<Rightarrow> 'state \<Rightarrow> bool) \<Rightarrow>
   ('state \<Rightarrow> 'acc \<Rightarrow> 'state \<Rightarrow> bool) \<Rightarrow>
   'state \<Rightarrow> 'acc \<Rightarrow> 'state \<Rightarrow> bool" where
  "trace_concat app R S source trace target \<longleftrightarrow>
    (\<exists>middle left_trace right_trace.
      app left_trace right_trace = trace \<and>
      R source left_trace middle \<and> S middle right_trace target)"

definition trace_id ::
  "'acc \<Rightarrow> 'state \<Rightarrow> 'acc \<Rightarrow> 'state \<Rightarrow> bool" where
  "trace_id nil source trace target \<longleftrightarrow>
    source = target \<and> trace = nil"

definition trace_indexed_union ::
  "(nat \<Rightarrow> 'state \<Rightarrow> 'acc \<Rightarrow> 'state \<Rightarrow> bool) \<Rightarrow>
   'state \<Rightarrow> 'acc \<Rightarrow> 'state \<Rightarrow> bool" where
  "trace_indexed_union X source trace target \<longleftrightarrow>
    (\<exists>n. X n source trace target)"

definition trace_equiv ::
  "('state \<Rightarrow> 'acc \<Rightarrow> 'state \<Rightarrow> bool) \<Rightarrow>
   ('state \<Rightarrow> 'acc \<Rightarrow> 'state \<Rightarrow> bool) \<Rightarrow> bool" where
  "trace_equiv R S \<longleftrightarrow>
    (\<forall>source trace target. R source trace target \<longleftrightarrow>
      S source trace target)"

definition trace_included ::
  "('state \<Rightarrow> 'acc \<Rightarrow> 'state \<Rightarrow> bool) \<Rightarrow>
   ('state \<Rightarrow> 'acc \<Rightarrow> 'state \<Rightarrow> bool) \<Rightarrow> bool" where
  "trace_included R S \<longleftrightarrow>
    (\<forall>source trace target. R source trace target \<longrightarrow>
      S source trace target)"

locale Trace_Accumulator =
  Rels.ACCUM app + Rels.ACCUM_NIL nil
  for app :: "'acc \<Rightarrow> 'acc \<Rightarrow> 'acc" and nil :: 'acc +
  assumes trace_app_assoc: "app (app x y) z = app x (app y z)"
    and trace_app_nil_l: "app nil x = x"
    and trace_app_nil_r: "app x nil = x"
begin

lemma trace_concat_assoc:
  "trace_equiv (trace_concat app (trace_concat app X Y) Z)
    (trace_concat app X (trace_concat app Y Z))"
  unfolding trace_equiv_def trace_concat_def
  using trace_app_assoc by metis

sublocale Trace_RELS_Closure: RELS_Closure
  "trace_concat app" "trace_id nil" trace_indexed_union trace_equiv trace_included
  apply standard
  subgoal by (simp add: trace_equiv_def)
  subgoal by (auto simp: trace_equiv_def)
  subgoal by (auto simp: trace_equiv_def)
  subgoal by (rule trace_concat_assoc)
  subgoal by (auto simp: trace_concat_def trace_id_def trace_equiv_def trace_app_nil_l)
  subgoal by (auto simp: trace_concat_def trace_id_def trace_equiv_def trace_app_nil_r)
  subgoal by (auto simp: trace_concat_def trace_equiv_def)
  subgoal by (auto simp: trace_concat_def trace_equiv_def)
  subgoal by (auto simp: trace_indexed_union_def trace_included_def)
  subgoal by (auto simp: trace_indexed_union_def trace_included_def)
  subgoal by (auto simp: trace_indexed_union_def trace_equiv_def)
  subgoal by (auto simp: trace_concat_def trace_indexed_union_def trace_equiv_def)
  subgoal by (auto simp: trace_concat_def trace_indexed_union_def trace_equiv_def)
  subgoal by (auto simp: trace_equiv_def trace_included_def)
  subgoal by (auto simp: trace_included_def)
  done

sublocale Trace_RELS_Closure_Observation: RELS_Closure_Observation
  "trace_concat app" "trace_id nil" trace_indexed_union trace_equiv trace_included
  "(\<lambda>R source trace target. R source trace target)" app
  by unfold_locales (auto simp: trace_concat_def trace_included_def)

lemma trace_rt_trans_nn:
  assumes "app left_trace right_trace = trace"
    "Trace_RELS_Closure.clos_refl_trans step source left_trace middle"
    "Trace_RELS_Closure.clos_refl_trans step middle right_trace target"
  shows "Trace_RELS_Closure.clos_refl_trans step source trace target"
  using assms
  by (rule Trace_RELS_Closure_Observation.observed_rt_trans_nn)

lemma trace_rt_trans_1n:
  assumes "app left_trace right_trace = trace"
    "step source left_trace middle"
    "Trace_RELS_Closure.clos_refl_trans step middle right_trace target"
  shows "Trace_RELS_Closure.clos_refl_trans step source trace target"
  using assms
  by (rule Trace_RELS_Closure_Observation.observed_rt_trans_1n)

lemma trace_rt_trans_n1:
  assumes "app left_trace right_trace = trace"
    "Trace_RELS_Closure.clos_refl_trans step source left_trace middle"
    "step middle right_trace target"
  shows "Trace_RELS_Closure.clos_refl_trans step source trace target"
  using assms
  by (rule Trace_RELS_Closure_Observation.observed_rt_trans_n1)

method transitivity_nn_three for x :: 'state and y1 :: 'acc and y2 :: 'acc =
  (rule trace_rt_trans_nn
    [where middle=x and left_trace=y1 and right_trace=y2])
method etransitivity_nn =
  (rule binary_rt_trans |
    rule trace_rt_trans_nn)

method transitivity_1n_three for x :: 'state and y1 :: 'acc and y2 :: 'acc =
  (rule trace_rt_trans_1n
    [where middle=x and left_trace=y1 and right_trace=y2])
method etransitivity_1n =
  (rule binary_rt_trans_1n |
    rule trace_rt_trans_1n)

method transitivity_n1_three for x :: 'state and y1 :: 'acc and y2 :: 'acc =
  (rule trace_rt_trans_n1
    [where middle=x and left_trace=y1 and right_trace=y2])
method etransitivity_n1 =
  (rule binary_rt_trans_n1 |
    rule trace_rt_trans_n1)

end

locale ListConn
begin
sublocale list_ACC: ACCUM "(@)" by unfold_locales
sublocale list_ACC_Nil: ACCUM_NIL "[]" by unfold_locales
sublocale list_ACC_LeftId: ACCUM_LeftId "(@)" "[]" by standard simp
sublocale list_ACC_RightId: ACCUM_RightId "(@)" "[]" by standard simp
sublocale list_ACC_Assoc: ACCUM_Assoc "(@)" "(@)" "(@)" "(@)"
  by standard simp

end

setup \<open>Sign.mandatory_path "ListConn"\<close>
consts X :: "(nat \<times> nat) \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) \<Rightarrow> bool"
setup \<open>Sign.parent_path\<close>

context ListConn
begin

sublocale lists: Trace_Accumulator "(@)" "[]"
  by standard simp_all

definition msteps :: "(nat \<times> nat) \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) \<Rightarrow> bool" where
  "msteps = lists.Trace_RELS_Closure.clos_refl_trans ListConn.X"

end

interpretation ListConn.list_ACC: ACCUM "(@)" by unfold_locales
interpretation ListConn.list_ACC_Nil: ACCUM_NIL "[]" by unfold_locales
interpretation ListConn.list_ACC_LeftId: ACCUM_LeftId "(@)" "[]" by standard simp
interpretation ListConn.list_ACC_RightId: ACCUM_RightId "(@)" "[]" by standard simp
interpretation ListConn.list_ACC_Assoc: ACCUM_Assoc "(@)" "(@)" "(@)" "(@)"
  by standard simp

locale NatFuncConn
begin

definition natfunc_cons :: "'a \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a" where
  "natfunc_cons a f n = (case n of 0 \<Rightarrow> a | Suc m \<Rightarrow> f m)"

fun natfunc_app :: "'a list \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a" where
  "natfunc_app [] f = f"
| "natfunc_app (x # xs) f = natfunc_cons x (natfunc_app xs f)"

lemma app_natfunc_app:
  "natfunc_app xs (natfunc_app ys f) = natfunc_app (xs @ ys) f"
  by (induction xs; simp add: natfunc_cons_def)

lemma natfunc_app_nil_l: "natfunc_app [] f = f" by simp

sublocale natfunc_ACC: ACCUM natfunc_app by unfold_locales
sublocale natfunc_ACC_Nil: ACCUM_NIL "[]" by unfold_locales
sublocale natfunc_ACC_LeftId: ACCUM_LeftId natfunc_app "[]" by standard simp
sublocale natfunc_ACC_Assoc: ACCUM_Assoc "(@)" natfunc_app natfunc_app natfunc_app
  by standard (simp add: app_natfunc_app)

end

declare NatFuncConn.natfunc_app.simps[simp]

interpretation NatFuncConn.natfunc_ACC: ACCUM NatFuncConn.natfunc_app by unfold_locales
interpretation NatFuncConn.natfunc_ACC_Nil: ACCUM_NIL "[]" by unfold_locales
interpretation NatFuncConn.natfunc_ACC_LeftId: ACCUM_LeftId NatFuncConn.natfunc_app "[]"
  by standard (simp add: NatFuncConn.natfunc_app_nil_l)
interpretation NatFuncConn.natfunc_ACC_Assoc:
  ACCUM_Assoc "(@)" NatFuncConn.natfunc_app NatFuncConn.natfunc_app NatFuncConn.natfunc_app
  by standard (simp add: NatFuncConn.app_natfunc_app)

locale StreamConn
begin

definition stream_app :: "'a list \<Rightarrow> 'a stream \<Rightarrow> 'a stream" where
  "stream_app xs s = shift xs s"

lemma app_stream_app:
  "stream_app xs (stream_app ys s) = stream_app (xs @ ys) s"
  by (simp add: stream_app_def)

lemma stream_app_nil_l: "stream_app [] s = s"
  by (simp add: stream_app_def)

sublocale stream_ACC: ACCUM stream_app by unfold_locales
sublocale stream_ACC_Nil: ACCUM_NIL "[]" by unfold_locales
sublocale stream_ACC_LeftId: ACCUM_LeftId stream_app "[]"
  by standard (simp add: stream_app_nil_l)
sublocale stream_ACC_Assoc: ACCUM_Assoc "(@)" stream_app stream_app stream_app
  by standard (simp add: app_stream_app)

end

interpretation StreamConn.stream_ACC: ACCUM StreamConn.stream_app by unfold_locales
interpretation StreamConn.stream_ACC_Nil: ACCUM_NIL "[]" by unfold_locales
interpretation StreamConn.stream_ACC_LeftId: ACCUM_LeftId StreamConn.stream_app "[]"
  by standard (simp add: StreamConn.stream_app_nil_l)
interpretation StreamConn.stream_ACC_Assoc:
  ACCUM_Assoc "(@)" StreamConn.stream_app StreamConn.stream_app StreamConn.stream_app
  by standard (simp add: StreamConn.app_stream_app)

text \<open>
  These are the HOL binary-relation specialisations of the source rules
  @{thm RELS_Closure.rt_trans}, @{thm RELS_Closure.rt_trans_1n}, and
  @{thm RELS_Closure.rt_trans_n1}.  In particular, the one-step side of the
  1n/n1 variants is not silently weakened to a reflexive-transitive step.

  The single-witness forms below use the proved binary-relation bridge.  The
  three-witness forms use @{locale RELS_Closure_Observation}: their first
  argument is a state and their last two arguments are accumulator values.
\<close>

method SIMPLIFY_TAC =
  (simp add: destruct_into_unnames_pred_def NatFuncConn.natfunc_cons_def StreamConn.stream_app_def)

ML \<open>
structure QCP_RelsDomain_Automation =
struct
  val simplify_rules =
    ["destruct_into_unnames_pred_def", "NatFuncConn.natfunc_cons_def", "StreamConn.stream_app_def"];
  val marker_rules =
    ["MarkerWrapper0_def", "MarkerWrapper1_def", "MarkerWrapper1N_def",
     "MarkerWrapper1i_def", "MarkerWrapper2_def", "MarkerWrapper2t_def"];

  fun simplify_rec ctxt term =
    QCP_SimpleC_Term_Rewrite.rewrite_with ctxt simplify_rules term;

  fun pattern1_inner transform ctxt term =
    let val result = simplify_rec ctxt term
    in
      if result aconv term
      then error "PATTERN1_INNER_TAC: no registered pattern occurs"
      else transform ctxt result
    end;

  fun add_marker_wrapper_rec ctxt term =
    QCP_SimpleC_Term_Rewrite.rewrite_with ctxt marker_rules term;

  val get_head = QCP_SimpleC_Term_Rewrite.head;
  val SIMPLIFY_TAC = simplify_rec;
  val PATTERN1_INNER_TAC = pattern1_inner;
  val add_MarkerWrapper_rec = add_marker_wrapper_rec;
  val ADD_MARKER_WRAPPER_TAC = add_marker_wrapper_rec;
end
\<close>

method PATTERN1_INNER_TAC =
  (simp add: destruct_into_unnames_pred_def NatFuncConn.natfunc_cons_def StreamConn.stream_app_def)
method add_MarkerWrapper_rec =
  (simp add: MarkerWrapper0_def MarkerWrapper1_def MarkerWrapper1N_def
    MarkerWrapper1i_def MarkerWrapper2_def MarkerWrapper2t_def)
method ADD_MARKER_WRAPPER_TAC = (add_MarkerWrapper_rec)
method get_head =
  (simp only: comp_apply)
method induction_1n uses H = (insert H; erule rtranclp_induct)
method induction_n1 uses H = (insert H; erule converse_rtranclp_induct)

unbundle no proper_relation_syntax

end


