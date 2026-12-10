theory Automation_Test
  imports FP.AllFramework
begin

context CompletePartialOrder_Setoid
begin

lemma solve_order_contract:
  assumes H: "order_rel RA x y"
  shows "order_rel RA x y"
  using H by (BourbakiWitt.solve_order "order_rel RA")

lemma solve_order_ind_contract:
  assumes H: "order_rel RA x y"
  shows "order_rel RA x y"
  using H by (BourbakiWitt.solve_order_ind "order_rel RA" n)

lemma solve_seq_mono_contract:
  assumes H: "Order_Operations.seq_mono RA T"
  shows "Order_Operations.seq_mono RA T"
  using H by (BourbakiWitt.solve_seq_mono "order_rel RA")

lemma solve_seq_upper_bound_contract:
  assumes H: "Order_Operations.seq_upper_bound RA T b"
  shows "Order_Operations.seq_upper_bound RA T b"
  using H by (BourbakiWitt.solve_seq_upper_bound "order_rel RA")

lemma solve_seq_mono_construct_contract:
  assumes step: "\<And>n. order_rel RA (T n) (T (Suc n))"
  shows "Order_Operations.seq_mono RA T"
  using step by (BourbakiWitt.solve_seq_mono "order_rel RA")

lemma solve_seq_upper_bound_construct_contract:
  assumes bound: "\<And>n. order_rel RA (T n) b"
  shows "Order_Operations.seq_upper_bound RA T b"
  using bound by (BourbakiWitt.solve_seq_upper_bound "order_rel RA")

definition automation_noop_witness :: bool where
  "automation_noop_witness \<longleftrightarrow> True"

lemma solve_order_ind_noop_contract: automation_noop_witness
  apply (BourbakiWitt.solve_order_ind R n)
  by (simp add: automation_noop_witness_def)

lemma solve_seq_mono_noop_contract: automation_noop_witness
  apply (BourbakiWitt.solve_seq_mono R)
  by (simp add: automation_noop_witness_def)

lemma solve_seq_upper_bound_noop_contract: automation_noop_witness
  apply (BourbakiWitt.solve_seq_upper_bound R)
  by (simp add: automation_noop_witness_def)

lemma solve_order_bottom_contract:
  "order_rel RA (bot BA) x"
  using CPO_least by (BourbakiWitt.solve_order "order_rel RA")

lemma solve_order_equiv_forward_contract:
  assumes "equiv EA x y"
  shows "order_rel RA x y"
  using assms by (BourbakiWitt.solve_order "order_rel RA")

lemma solve_order_equiv_reverse_contract:
  assumes eqv: "equivp (equiv EA)" and H: "equiv EA y x"
  shows "order_rel RA x y"
  using assms by (BourbakiWitt.solve_order "order_rel RA")

lemma solve_order_limit_left_contract:
  assumes mono: "Order_Operations.seq_mono RA T" and bound: "\<And>n. order_rel RA (T n) y"
  shows "order_rel RA (omega_lub OA T) y"
  using mono bound by (BourbakiWitt.solve_order "order_rel RA")

lemma solve_order_limit_mono_contract:
  assumes eqv: "equivp (equiv EA)"
    and left: "Order_Operations.seq_mono RA T1" and right: "Order_Operations.seq_mono RA T2"
    and point: "lift_rel2 (order_rel RA) T1 T2"
  shows "order_rel RA (omega_lub OA T1) (omega_lub OA T2)"
  using assms by (BourbakiWitt.solve_order "order_rel RA")

lemma solve_order_seq_step_contract:
  assumes "Order_Operations.seq_mono RA T"
  shows "order_rel RA (T n) (T (Suc n))"
  using assms by (BourbakiWitt.solve_order "order_rel RA")

lemma solve_order_seq_bound_contract:
  assumes "Order_Operations.seq_upper_bound RA T b"
  shows "order_rel RA (T n) b"
  using assms by (BourbakiWitt.solve_order "order_rel RA")

lemma solve_order_proper1_contract:
  assumes proper: "Proper (respectful (order_rel RA) R) f"
    and ab: "order_rel RA a b"
  shows "R (f a) (f b)"
  using proper ab by (BourbakiWitt.solve_order R)

lemma solve_order_proper2_contract:
  assumes proper:
      "Proper (respectful R1 (respectful R2 R3)) f"
    and aa: "R1 a a'" and bb: "R2 b b'"
  shows "R3 (f a b) (f a' b')"
  using proper aa bb by (BourbakiWitt.solve_order R3)

lemma solve_order_proper3_contract:
  assumes proper:
      "Proper (respectful R1 (respectful R2 (respectful R3 R4))) f"
    and aa: "R1 a a'" and bb: "R2 b b'" and cc: "R3 c c'"
  shows "R4 (f a b c) (f a' b' c')"
  using proper aa bb cc by (BourbakiWitt.solve_order R4)

text \<open>The seven owner-specific unfolding methods are exercised in the
  corresponding semantic test contexts; their stable entries remain separate
  in @{file "../../docs/REPRESENTATION_CONDITIONS.md"}.\<close>

end

context PO_sets_Context
begin

lemma PO_sets_unfold_PO_defs_contract:
  "order_rel R_sets x y \<longleftrightarrow> included x y"
  by (PO_sets_unfold_PO_defs)

end

lemma PO_lift_unfold_PO_defs_contract:
  "order_rel (Order_Operations.R_lift RA) f g \<longleftrightarrow> (\<forall>x. order_rel RA (f x) (g x))"
  by (PO_lift_unfold_PO_defs)

context CL_sets_Context
begin

lemma CL_sets_unfold_CL_defs_contract:
  "lub Lub_sets X = general_union X \<and> glb Glb_sets X = general_intersect X"
  by (CL_sets_unfold_CL_defs)

end

context CPO_sets_Context
begin

lemma CPO_sets_unfold_CPO_defs_contract:
  "omega_lub oLub_sets T = indexed_union T \<and> bot Bot_sets = empty"
  by (CPO_sets_unfold_CPO_defs)

end

lemma CPO_Prop_unfold_CPO_defs_contract:
  "order_rel R_Prop P Q \<longleftrightarrow> (P \<longrightarrow> Q)"
  by (CPO_Prop_unfold_CPO_defs)

lemma CPO_Prop_flip_unfold_CPO_defs_contract:
  "order_rel R_Prop_flip P Q \<longleftrightarrow> (Q \<longrightarrow> P)"
  by (CPO_Prop_flip_unfold_CPO_defs)

context CPO_lift_Context
begin

lemma CPO_lift_unfold_CPO_defs_contract:
  "omega_lub oLub_lift T x = omega_lub OA (\<lambda>n. T n x) \<and>
    bot Bot_lift x = bot BA"
  by (CPO_lift_unfold_CPO_defs)

end

end
