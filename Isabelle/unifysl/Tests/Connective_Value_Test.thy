theory Connective_Value_Test
  imports Unifysl.IterSepcon Unifysl.TheoryOfIteratedConnectives
begin

definition choose_negation :: "bool \<Rightarrow> bool \<Rightarrow> bool" where
  "choose_negation b = (if b then Not else id)"

lemma selected_value_is_observable:
  "NegFalse2True (choose_negation b) False \<longleftrightarrow> b"
  by (cases b; simp add: choose_negation_def NegFalse2True_def)

definition returned_connective :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "returned_connective b = OrNeg2And (\<lambda>x y. x \<or> y) (choose_negation b)"

lemma returned_dictionary_instances:
  "\<not> returned_connective True False True \<and> returned_connective False False True"
  by (simp add: returned_connective_def OrNeg2And_def choose_negation_def)

lemma arbitrary_operations_normal:
  fixes or_op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and neg_op :: "'a \<Rightarrow> 'a"
  shows "AndDefinition_Or_Neg (OrNeg2And or_op neg_op) or_op neg_op"
  by (rule OrNeg2And_Normal)

lemma fold_direction_without_laws:
  "FoldLeftAnd2IterAnd (\<lambda>x y::nat. 10*x+y) 0 [1,2] = 12"
  "FoldRightAnd2IterAnd (\<lambda>x y::nat. 10*x+y) 0 [1,2] = 30"
  "FoldLeftSepcon2IterSepcon (\<lambda>x y::nat. 10*x+y) 0 [1,2] = 12"
  "FoldRightSepcon2IterSepcon (\<lambda>x y::nat. 10*x+y) 0 [1,2] = 30"
  by (simp_all add: FoldLeftAnd2IterAnd_def FoldRightAnd2IterAnd_def
      FoldLeftSepcon2IterSepcon_def FoldRightSepcon2IterSepcon_def)

ML \<open>
  val _ = List.app (fn th => if Thm.nprems_of th = 0 then ()
    else error "Value constructor requires extra laws")
    [@{thm OrNeg2And_def}, @{thm AndImp2Iff_def}, @{thm FalseImp2True_def},
     @{thm FalseImp2Neg_def}, @{thm ImpNeg2Or_def}, @{thm NegFalse2True_def},
     @{thm NegTrue2False_def}, @{thm FoldLeftAnd2IterAnd_def},
     @{thm FoldRightAnd2IterAnd_def}, @{thm FoldLeftSepcon2IterSepcon_def},
     @{thm FoldRightSepcon2IterSepcon_def}];
\<close>

end
