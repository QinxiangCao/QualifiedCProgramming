theory Relations_Test
  imports AUXLib.relations
begin

context AUX_PartialOrder_Setoid
begin

interpretation source_reflexivity: relations.Reflexive_Setoid RA EA
  by unfold_locales (rule PO_Reflexive_Setoid)

interpretation source_antisymmetry: relations.AntiSymmetric_Setoid RA EA
  by unfold_locales (rule PO_AntiSymmetric_Setoid)

end

lemma omega_lub_components:
  "Order_Operations.is_omega_lub RA xs a \<Longrightarrow>
    Order_Operations.is_omega_ub RA xs a \<and>
      Order_Operations.is_lb RA (Order_Operations.is_omega_ub RA xs) a"
  by (simp add: Order_Operations.is_omega_lub_def)

definition Nat_Order :: "nat Order" where
  "Nat_Order = \<lparr>order_rel = (\<le>)\<rparr>"

definition Nat_Reverse_Order :: "nat Order" where
  "Nat_Reverse_Order = \<lparr>order_rel = (\<lambda>x y. y \<le> x)\<rparr>"

definition Bool_Order :: "bool Order" where
  "Bool_Order = \<lparr>order_rel = (\<longrightarrow>)\<rparr>"

definition Int_Order :: "int Order" where
  "Int_Order = \<lparr>order_rel = (\<le>)\<rparr>"

lemma cross_type_mono_contract:
  "Mono_Operations.mono Nat_Order Int_Order int"
  by (auto simp: Mono_Operations.mono_def Nat_Order_def Int_Order_def)

lemma three_carrier_composition:
  "Mono_Operations.mono Bool_Order Int_Order
    (int \<circ> (\<lambda>b. if b then 1 else 0))"
  by (rule relations.compose_mono[where RB=Nat_Order];
      auto simp: Mono_Operations.mono_def Bool_Order_def Nat_Order_def Int_Order_def)

lemma reverse_order_is_not_interchangeable:
  "\<not> Mono_Operations.mono Nat_Reverse_Order Int_Order int"
proof
  assume h: "Mono_Operations.mono Nat_Reverse_Order Int_Order int"
  have all: "\<forall>x y::nat. y \<le> x \<longrightarrow> int x \<le> int y"
    using h unfolding Mono_Operations.mono_def Nat_Reverse_Order_def Int_Order_def
    by simp
  have bad: "int (1::nat) \<le> int (0::nat)"
    using all[rule_format, where x=1 and y=0] by simp
  then show False by simp
qed

context Mono_Operations
begin
lemma local_cross_carrier_interface:
  "mono f \<longleftrightarrow> (\<forall>x y. order_rel RA x y \<longrightarrow> order_rel RB (f x) (f y))"
  by (simp add: mono_def)
end

lemma identity_continuous_contract:
  assumes refl: "\<And>x. equiv EA x x"
  shows "Continuous_Operations.continuous RA OA EA OA id"
  using refl by (simp add: Continuous_Operations.continuous_def)

context OmegaCompletePartialOrder_Setoid
begin

lemma BW_initial_direction:
  "BW_LFix f = omega_lub (\<lambda>n. iter n f bot)"
  by (simp add: AUX_OmegaFix_Operations.BW_LFix_def)

lemma BW_FP_adapter_contract:
  "BW_LFix f = OmegaFix_Operations.BW_fix (to_FP_OmegaLub OA) (to_FP_Bot BA) f"
  by (rule BW_LFix_FP_bridge)

end

lemma while_orders_are_distinct:
  "order_rel R_while_err P Q \<longleftrightarrow> (\<forall>x. P x \<longrightarrow> Q x)"
  by (simp add: R_while_err_def)

lemma relation_records_are_first_class:
  fixes choose_order :: "('a \<Rightarrow> bool) Order \<Rightarrow> ('a \<Rightarrow> bool) Order"
    and choose_lub :: "('a \<Rightarrow> bool) relations.OmegaLub \<Rightarrow>
      ('a \<Rightarrow> bool) relations.OmegaLub"
  shows "order_rel (choose_order R_while_err) = order_rel (choose_order R_while_err)"
    "omega_lub (choose_lub oLub_while_err) = omega_lub (choose_lub oLub_while_err)"
  by simp_all

definition alternate_lub :: "('a \<Rightarrow> bool) relations.OmegaLub" where
  "alternate_lub = \<lparr>relations.OmegaLub.omega_lub = (\<lambda>X. X 0)\<rparr>"

definition alternate_bot :: "('a \<Rightarrow> bool) relations.Bot" where
  "alternate_bot = \<lparr>relations.Bot.bot = (\<lambda>_. True)\<rparr>"

lemma same_carrier_instances_remain_distinct:
  "omega_lub oLub_while_err X x = (\<exists>n. X n x)"
  "omega_lub alternate_lub X = X 0"
  "bot Bot_while_err x = False"
  "bot alternate_bot x = True"
  by (simp_all add: oLub_while_err_def alternate_lub_def
      Bot_while_err_def alternate_bot_def)

lemma omega_fix_operation_instances_remain_distinct:
  "AUX_OmegaFix_Operations.BW_LFix oLub_while_err Bot_while_err id x = False"
  "AUX_OmegaFix_Operations.BW_LFix alternate_lub alternate_bot id x = True"
proof -
  have iter_id: "iter n id y = y" for n y
    by (induction n) simp_all
  show "AUX_OmegaFix_Operations.BW_LFix oLub_while_err Bot_while_err id x = False"
    by (simp add: AUX_OmegaFix_Operations.BW_LFix_def
        oLub_while_err_def Bot_while_err_def iter_id)
  show "AUX_OmegaFix_Operations.BW_LFix alternate_lub alternate_bot id x = True"
    by (simp add: AUX_OmegaFix_Operations.BW_LFix_def
        alternate_lub_def alternate_bot_def iter_id)
qed

ML \<open>
  val relation_operation_definitions =
    [@{thm Order_Operations.is_lb_def},
     @{thm Order_Operations.is_ub_def},
     @{thm Order_Operations.is_omega_lb_def},
     @{thm Order_Operations.is_omega_ub_def},
     @{thm Order_Operations.is_omega_lub_def},
     @{thm Order_Operations.increasing_def},
     @{thm Order_Operations.is_least_def},
     @{thm Mono_Operations.mono_def},
     @{thm Continuous_Operations.continuous_def},
     @{thm AUX_OmegaFix_Operations.BW_LFix_def}]
  val _ =
    if List.all (fn thm => Thm.nprems_of thm = 0) relation_operation_definitions
    then ()
    else error "an AUX relations operation definition unexpectedly depends on laws"
\<close>

end
