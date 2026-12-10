theory KnasterTarski_Test
  imports FP.AllFramework
begin

definition Bool_Lub :: "bool Lub" where
  "Bool_Lub = \<lparr>lub = (\<lambda>T. \<exists>x. T x \<and> x)\<rparr>"
definition Bool_Glb :: "bool Glb" where
  "Bool_Glb = \<lparr>glb = All\<rparr>"

interpretation Bool_CL:
  CompleteLattice_Setoid R_Prop Equiv_Prop Bool_Lub Bool_Glb
proof standard
  show "Order_Operations.least_upper_bound R_Prop T (lub Bool_Lub T)" for T
  proof (unfold Order_Operations.least_upper_bound_def, intro conjI)
    show "Order_Operations.upper_bound R_Prop T (lub Bool_Lub T)"
      by (simp add: Order_Operations.upper_bound_def R_Prop_def Bool_Lub_def; blast)
    show "\<forall>bnd'. Order_Operations.upper_bound R_Prop T bnd' \<longrightarrow>
        order_rel R_Prop (lub Bool_Lub T) bnd'"
    proof (intro allI impI)
      fix bnd'
      assume upper: "Order_Operations.upper_bound R_Prop T bnd'"
      show "order_rel R_Prop (lub Bool_Lub T) bnd'"
      proof (simp only: R_Prop_def Bool_Lub_def Order.select_convs Lub.select_convs;
          intro impI)
        assume exists: "\<exists>x. T x \<and> x"
        then obtain x where Tx: "T x" and x_true: x by blast
        from upper have "T x \<longrightarrow> x \<longrightarrow> bnd'"
          by (simp add: Order_Operations.upper_bound_def R_Prop_def)
        with Tx x_true show bnd' by blast
      qed
    qed
  qed
  show "equiv Equiv_Prop (lub Bool_Lub T1) (lub Bool_Lub T2)"
    if "\<And>a. T1 a \<longleftrightarrow> T2 a" for T1 T2
    using that by (auto simp: Equiv_Prop_def Bool_Lub_def)
qed

lemma KT_constant_true:
  "CompleteLattice_Operations.KT_fix_l R_Prop Bool_Lub (\<lambda>_. True) = True"
  by (simp add: CompleteLattice_Operations.KT_fix_l_def Order_Lub_Operations.glb_of_lub_def Order_Operations.greater_than_fp_def Order_Operations.lower_bound_def
      Bool_Lub_def R_Prop_def; blast)

lemma KT_greatest_true:
  "CompleteLattice_Operations.KT_fix_g R_Prop Bool_Lub (\<lambda>_. True) = True"
  by (simp add: CompleteLattice_Operations.KT_fix_g_def Order_Operations.lower_than_fp_def Bool_Lub_def R_Prop_def; blast)

end
