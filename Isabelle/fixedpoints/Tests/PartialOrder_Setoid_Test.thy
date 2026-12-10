theory PartialOrder_Setoid_Test
  imports FP.PartialOrder_Setoid
begin

definition parity_Order :: "int Order" where
  "parity_Order = \<lparr>order_rel = (\<lambda>x y. x mod 2 \<le> y mod 2)\<rparr>"

definition parity_Equiv :: "int Equiv" where
  "parity_Equiv = \<lparr>equiv = (\<lambda>x y. x mod 2 = y mod 2)\<rparr>"

interpretation parity_PO: PartialOrder_Setoid parity_Order parity_Equiv
  by standard (auto simp: parity_Order_def parity_Equiv_def intro: order_trans)

lemma parity_is_not_equality: "equiv parity_Equiv 1 3" "1 \<noteq> (3::int)"
  by (simp_all add: parity_Equiv_def)

lemma pointwise_lift_test:
  "lift_rel2 (order_rel parity_Order) f g \<longleftrightarrow>
    (\<forall>x. f x mod 2 \<le> g x mod 2)"
  by (simp add: lift_rel2_def parity_Order_def)

end
