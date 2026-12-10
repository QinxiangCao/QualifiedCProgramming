theory Carrier_Relative_Test
  imports Unifysl.Sound_Flat
begin

section \<open>Kripke fibers observe only their soft carrier\<close>

definition bool_worlds :: "unit \<Rightarrow> bool soft_type" where
  "bool_worlds _ = {False}"

definition build_left :: "unit \<Rightarrow> bool \<Rightarrow> nat" where
  "build_left _ w = (if w then 1 else 0)"

definition build_right :: "unit \<Rightarrow> bool \<Rightarrow> nat" where
  "build_right _ w = (if w then 2 else 0)"

definition nat_denotation :: "unit \<Rightarrow> nat \<Rightarrow> bool" where
  "nat_denotation _ n \<longleftrightarrow> n = 0"

lemma build_model_outside_fiber_unobservable:
  "KripkeSemantics.Kdenotation bool_worlds build_left nat_denotation () () =
    KripkeSemantics.Kdenotation bool_worlds build_right nat_denotation () ()"
  apply (rule Kdenotation_cong_on)
  unfolding bool_worlds_def build_left_def build_right_def by simp

definition relation_left :: "bool Relation" where
  "relation_left x y \<longleftrightarrow> (\<not> x \<and> \<not> y) \<or> x"

definition relation_right :: "bool Relation" where
  "relation_right x y \<longleftrightarrow> (\<not> x \<and> \<not> y) \<or> y"

lemma relation_outside_fiber_unobservable:
  "kripke_impp_on {False} relation_left X Y =
    kripke_impp_on {False} relation_right X Y"
  apply (rule kripke_impp_on_rel_cong)
  unfolding relation_left_def relation_right_def by auto

lemma empty_fiber_connectives:
  "kripke_truep_on ({} :: bool set) = {}"
  "kripke_impp_on ({} :: bool set) R X Y = {}"
  "WeakSemantics_sepcon_on ({} :: bool set) J X Y = {}"
  "WeakSemantics_wand_on ({} :: bool set) J X Y = {}"
  "EmpSemantics_emp_on ({} :: bool set) U = {}"
  unfolding kripke_truep_on_def kripke_impp_on_def
    WeakSemantics_sepcon_on_def WeakSemantics_sepcon_def
    WeakSemantics_wand_on_def EmpSemantics_emp_on_def by auto

section \<open>Separation laws need hold only inside the fiber\<close>

definition bool_carrier :: "bool soft_type" where
  "bool_carrier = {False}"

definition outside_bad_join :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "outside_bad_join a b c \<longleftrightarrow>
    (\<not> a \<and> \<not> b \<and> \<not> c) \<or> (a \<and> \<not> b \<and> c)"

definition carrier_join :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "carrier_join a b c \<longleftrightarrow> \<not> a \<and> \<not> b \<and> \<not> c"

definition bool_unit :: "bool \<Rightarrow> bool" where
  "bool_unit u \<longleftrightarrow> \<not> u"

lemma raw_join_violates_commutativity_outside:
  "outside_bad_join True False True \<and>
    \<not> outside_bad_join False True True"
  unfolding outside_bad_join_def by simp

interpretation carrier_sa:
  SeparationAlgebra_on bool_carrier outside_bad_join
  by unfold_locales
    (auto simp: bool_carrier_def outside_bad_join_def join_on_def)

interpretation carrier_unit:
  UnitJoinRelation_on bool_carrier bool_unit outside_bad_join
  by unfold_locales
    (auto simp: bool_carrier_def bool_unit_def outside_bad_join_def
      unit_on_def join_on_def)

lemma outside_join_values_unobservable:
  "WeakSemantics_sepcon_on bool_carrier outside_bad_join X Y =
      WeakSemantics_sepcon_on bool_carrier carrier_join X Y"
  "WeakSemantics_wand_on bool_carrier outside_bad_join X Y =
      WeakSemantics_wand_on bool_carrier carrier_join X Y"
  unfolding WeakSemantics_sepcon_on_def WeakSemantics_sepcon_def
    WeakSemantics_wand_on_def WeakSemantics_wand_def bool_carrier_def
    outside_bad_join_def carrier_join_def join_on_def
  by auto

section \<open>Wand keeps Rocq's join m m1 m2 direction\<close>

definition directional_join :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "directional_join m m1 m2 \<longleftrightarrow> \<not> m \<and> m1 \<and> \<not> m2"

lemma wand_direction_guard:
  "True \<in> WeakSemantics_wand_on UNIV directional_join {False} {True}"
  "True \<notin> WeakSemantics_wand_on UNIV
    (\<lambda>m m1 m2. directional_join m1 m m2) {False} {True}"
  unfolding WeakSemantics_wand_on_def WeakSemantics_wand_def
    directional_join_def by auto

end
