theory AUXLib_Test
  imports AUXLib.BinaryTree_Model AUXLib.relations
begin

definition abs_equiv :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "abs_equiv x y \<longleftrightarrow> \<bar>x\<bar> = \<bar>y\<bar>"

definition abs_less :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "abs_less x y \<longleftrightarrow> \<bar>x\<bar> < \<bar>y\<bar>"

definition abs_compare :: "int \<Rightarrow> int \<Rightarrow> order_decision" where
  "abs_compare x y = linorder_compare \<bar>x\<bar> \<bar>y\<bar>"

interpretation Abs_Order: OrderedTypeFullFacts_Sig abs_equiv abs_less
  abs_compare abs_equiv
proof standard
  show "equivp abs_equiv"
  proof (rule equivpI)
    show "reflp abs_equiv" by (rule reflpI; simp add: abs_equiv_def)
    show "symp abs_equiv" by (rule sympI; auto simp: abs_equiv_def)
    show "transp abs_equiv" by (rule transpI; auto simp: abs_equiv_def)
  qed
qed (auto simp: abs_equiv_def abs_less_def abs_compare_def linorder_compare_def)

interpretation Abs_Order_Dec: OrderedTypeFullDecFacts abs_equiv abs_less
  abs_compare abs_equiv
  by unfold_locales

lemma abs_order_equates_opposites:
  "Abs_Order_Dec.dec (1::int) (-1) = order_eq"
  by (simp add: Abs_Order_Dec.dec_def abs_compare_def linorder_compare_def)

lemma function_update_contract:
  "vmap_update f x v x = v"
  by (simp add: vmap_update_def)

lemma relation_iteration_contract:
  "(f ^^ Suc n) x = f ((f ^^ n) x)"
  by simp

end
