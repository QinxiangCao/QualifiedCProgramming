theory Model_Test
  imports Unifysl.Facade
begin

section \<open>Disjoint finite-resource model\<close>

definition set_join :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> bool" where
  "set_join a b c \<longleftrightarrow> a \<inter> b = {} \<and> c = a \<union> b"

definition set_unit :: "'a set \<Rightarrow> bool" where
  "set_unit a \<longleftrightarrow> a = {}"

interpretation set_model: demo932 set_join set_unit
  by unfold_locales (auto simp: set_join_def set_unit_def)

lemma set_model_core_smoke:
  "set_model.logic_equiv (set_model.sepcon x set_model.emp) x"
  using set_model.logic_equiv_sepcon_emp .

lemma set_model_sepcon_laws_smoke:
  "set_model.logic_equiv (set_model.sepcon x y) (set_model.sepcon y x) \<and>
   set_model.logic_equiv
      (set_model.sepcon x (set_model.sepcon y z))
      (set_model.sepcon (set_model.sepcon x y) z)"
  using set_model.logic_equiv_sepcon_comm set_model.logic_equiv_sepcon_assoc by blast

lemma set_model_wand_adjoint_smoke:
  "set_model.derivable1 (set_model.sepcon x y) z \<longleftrightarrow>
   set_model.derivable1 x (set_model.wand y z)"
  using set_model.derivable1s_wand_sepcon_adjoint .

lemma set_model_iter_append_smoke:
  "set_model.logic_equiv
     (set_model.sepcon (set_model.iter_sepcon xs) (set_model.iter_sepcon ys))
     (set_model.iter_sepcon (xs @ ys))"
  unfolding set_model.logic_equiv_def
  using set_model.derivable1_sepcon_iter_sepcon1
    set_model.derivable1_sepcon_iter_sepcon2 by blast

section \<open>Non-deterministic hypermonoid\<close>

definition hyper_join :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "hyper_join a b c \<longleftrightarrow>
    (\<not> a \<and> c = b) \<or> (\<not> b \<and> c = a) \<or> (a \<and> b)"

definition hyper_unit :: "bool \<Rightarrow> bool" where
  "hyper_unit a \<longleftrightarrow> (\<not> a)"

interpretation hyper_model: demo932 hyper_join hyper_unit
  by unfold_locales (auto simp: hyper_join_def hyper_unit_def)

lemma hyper_join_is_not_deterministic:
  "hyper_join True True False \<and> hyper_join True True True \<and> False \<noteq> True"
  unfolding hyper_join_def by simp

section \<open>Multiple tagged units\<close>

datatype tagged_resource = Unit0 | Unit1

definition tagged_unit :: "tagged_resource \<Rightarrow> bool" where
  "tagged_unit _ \<longleftrightarrow> True"

definition tagged_join ::
  "tagged_resource \<Rightarrow> tagged_resource \<Rightarrow> tagged_resource \<Rightarrow> bool" where
  "tagged_join a b c \<longleftrightarrow> a = b \<and> b = c"

interpretation tagged_model: demo932 tagged_join tagged_unit
  by unfold_locales (auto simp: tagged_join_def tagged_unit_def)

lemma tagged_model_has_distinct_units:
  "tagged_unit Unit0 \<and> tagged_unit Unit1 \<and> Unit0 \<noteq> Unit1"
  unfolding tagged_unit_def by simp

end
