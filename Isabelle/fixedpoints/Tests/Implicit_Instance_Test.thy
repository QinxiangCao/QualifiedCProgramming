theory Implicit_Instance_Test
  imports FP.AllFramework
begin

interpretation Forward_Order: Order_Operations R_Prop .
interpretation Reverse_Order: Order_Operations R_Prop_flip .

context includes order_scope
begin
lemma explicit_order_notation:
  "(R_Prop : False \<preceq>\<^sub>F True) \<longleftrightarrow> order_rel R_Prop False True"
  "(Equiv_Prop : True \<approx>\<^sub>F True) \<longleftrightarrow> equiv Equiv_Prop True True"
  by (rule refl)+
end

context Order_Operations
begin
lemma local_order_interfaces:
  "upper_bound T y \<longleftrightarrow> (\<forall>x. T x \<longrightarrow> order_rel RA x y)"
  by (simp add: upper_bound_def)
end

ML \<open>
val _ = if can (Syntax.read_prop @{context})
  "(R_Prop : False \<preceq>\<^sub>F True)"
  then error "FP order notation escaped its bundle" else ();
\<close>

lemma order_instances_remain_distinct:
  "Order_Operations.upper_bound R_Prop (\<lambda>x. x = False) True"
  "\<not> Order_Operations.upper_bound R_Prop_flip (\<lambda>x. x = False) True"
  by (auto simp: Order_Operations.upper_bound_def R_Prop_def R_Prop_flip_def)

definition First_Omega :: "bool OmegaLub" where
  "First_Omega = \<lparr>omega_lub = (\<lambda>T. T 0)\<rparr>"

definition False_Bot :: "bool Bot" where
  "False_Bot = \<lparr>bot = False\<rparr>"

definition True_Bot :: "bool Bot" where
  "True_Bot = \<lparr>bot = True\<rparr>"

interpretation False_Fix: OmegaFix_Operations First_Omega False_Bot .
interpretation True_Fix: OmegaFix_Operations First_Omega True_Bot .

lemma local_fixedpoint_interfaces:
  "False_Fix.BW_fix id = False"
  "True_Fix.BW_fix id = True"
  unfolding False_Fix.BW_fix_def True_Fix.BW_fix_def
  by (simp_all add: First_Omega_def False_Bot_def True_Bot_def)

lemma omega_fix_instances_remain_distinct:
  "OmegaFix_Operations.BW_fix First_Omega False_Bot id = False"
  "OmegaFix_Operations.BW_fix First_Omega True_Bot id = True"
  by (simp_all add: OmegaFix_Operations.BW_fix_def First_Omega_def
      False_Bot_def True_Bot_def)

definition Bool_Exists_Lub :: "bool Lub" where
  "Bool_Exists_Lub = \<lparr>lub = (\<lambda>T. \<exists>x. T x \<and> x)\<rparr>"

interpretation Forward_CL:
  CompleteLattice_Operations R_Prop Equiv_Prop Bool_Exists_Lub undefined .
interpretation Reverse_CL:
  CompleteLattice_Operations R_Prop_flip Equiv_Prop Bool_Exists_Lub undefined .

lemma kt_order_instances_remain_distinct:
  "CompleteLattice_Operations.KT_fix_g R_Prop Bool_Exists_Lub (\<lambda>_. False) = False"
  "CompleteLattice_Operations.KT_fix_g R_Prop_flip Bool_Exists_Lub (\<lambda>_. False) = True"
  by (auto simp: CompleteLattice_Operations.KT_fix_g_def
      Order_Operations.lower_than_fp_def Bool_Exists_Lub_def
      R_Prop_def R_Prop_flip_def)

definition Nat_Equiv :: "nat Equiv" where
  "Nat_Equiv = \<lparr>equiv = (=)\<rparr>"

definition Nat_First_Omega :: "nat OmegaLub" where
  "Nat_First_Omega = \<lparr>omega_lub = (\<lambda>T. T 0)\<rparr>"

interpretation Bool_Nat_Continuous:
  SeqContinuous_Operations R_Prop First_Omega Nat_Equiv Nat_First_Omega .

lemma cross_carrier_instances_remain_distinct:
  "SeqContinuous_Operations.seq_continuous
    R_Prop First_Omega Nat_Equiv Nat_First_Omega (\<lambda>_. 0)"
  by (simp add: SeqContinuous_Operations.seq_continuous_def
      Order_Operations.seq_mono_def R_Prop_def First_Omega_def
      Nat_Equiv_def Nat_First_Omega_def)

ML \<open>
  val operation_definition_facts =
    [@{thm Equiv_Operations.fixpoint_def},
     @{thm Order_Equiv_Operations.least_fixpoint_def},
     @{thm Order_Equiv_Operations.greatest_fixpoint_def},
     @{thm Order_Operations.upper_bound_def},
     @{thm Order_Operations.least_upper_bound_def},
     @{thm Order_Operations.lower_bound_def},
     @{thm Order_Operations.greatest_lower_bound_def},
     @{thm Order_Operations.lower_than_fp_def},
     @{thm Order_Operations.greater_than_fp_def},
     @{thm Order_Lub_Operations.glb_of_lub_def},
     @{thm CompleteLattice_Operations.KT_fix_g_def},
     @{thm CompleteLattice_Operations.KT_fix_l_def},
     @{thm Order_Operations.seq_upper_bound_def},
     @{thm Order_Operations.seq_least_upper_bound_def},
     @{thm Order_Operations.least_element_def},
     @{thm Order_Operations.seq_mono_def},
     @{thm Equiv_Operations.limit_congr_def},
     @{thm SeqContinuous_Operations.seq_continuous_def},
     @{thm OmegaFix_Operations.BW_fix_def},
     @{thm Order_Operations.R_lift_def}, @{thm Equiv_Operations.Equiv_lift_def}]
  val _ =
    if List.all (fn thm => Thm.nprems_of thm = 0) operation_definition_facts
    then ()
    else error "an FP operation definition unexpectedly depends on locale laws"
\<close>

context Order_Operations
begin

lemma implicit_lift_order:
  "order_rel R_lift f g \<longleftrightarrow> (\<forall>x. order_rel RA (f x) (g x))"
  by (simp add: R_lift_def lift_rel2_def)

end

context Equiv_Operations
begin

lemma implicit_lift_equiv:
  "equiv Equiv_lift f g \<longleftrightarrow> (\<forall>x. equiv EA (f x) (g x))"
  by (simp add: Equiv_lift_def lift_rel2_def)

end

end
