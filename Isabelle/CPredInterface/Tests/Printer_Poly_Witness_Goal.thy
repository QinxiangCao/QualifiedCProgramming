theory Printer_Poly_Witness_Goal imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" begin
named_theorems poly_proofs
locale Poly_Operations = QCP32BE_Operations
begin
unbundle qcp_sac
abbreviation reverse_entail_wit_2_split_goal_1 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st411 itself => bool" where
  "reverse_entail_wit_2_split_goal_1 TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st411) \<equiv>
    (\<forall> (p_pre::int) (l::('sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st411 list)) (w::int) (v::int).
      ((w = 0) \<longrightarrow>
      (v = p_pre) \<longrightarrow>
      (l = ((rev ([] :: 'sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st411 list) :: ('sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st411 list)) @ l))))"

abbreviation reverse_entail_wit_4_split_goal_1 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st411 itself => bool" where
  "reverse_entail_wit_4_split_goal_1 TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st411) \<equiv>
    (\<forall> (l::('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st411 list)) (l1_2::('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st411 list)) (l2_2::('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st411 list)) (x::'sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st411) (xs::('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st411 list)) (v::int).
      ((l = ((rev l1_2 :: ('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st411 list)) @ l2_2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2_2 = (Cons x xs)) \<longrightarrow>
      (l = ((rev (Cons x l1_2) :: ('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st411 list)) @ xs))))"

abbreviation two_types :: "'a itself => 'b itself => bool" where
  "two_types TYPE('a) TYPE('b) \<equiv> (\<forall>f::'a => 'b. \<forall>xs::'a list. map f (rev xs) = rev (map f xs))"

abbreviation default_value :: "'a itself => bool" where
  "default_value TYPE('a) \<equiv> (\<forall>d::'a. Znth (-1) ([]::'a list) d = d)"

abbreviation ordered :: "'a::linorder itself => bool" where
  "ordered TYPE('a) \<equiv> (\<forall>x::'a. x \<le> x)"

abbreviation type_independent :: "'a itself => bool" where
  "type_independent TYPE('a) \<equiv> True"

abbreviation spatial_all :: "'a itself => bool" where
  "spatial_all TYPE('a) \<equiv> (\<forall>P::'a => FunAssertion.SL.model Model_L. \<forall>x::'a. (ALL a. P a) |-- P x)"
end
locale Poly_Correct = Poly_Operations +
 fixes TA :: "'a itself" and TB :: "'b itself" and TC :: "'c::linorder itself"
 assumes proof_of_reverse_entail_wit_2_split_goal_1: "reverse_entail_wit_2_split_goal_1 TYPE('a)"
 and proof_of_reverse_entail_wit_4_split_goal_1: "reverse_entail_wit_4_split_goal_1 TYPE('a)"
 and proof_of_two_types: "two_types TYPE('a) TYPE('b)"
 and proof_of_default_value: "default_value TYPE('a)"
 and proof_of_ordered: "ordered TYPE('c)"
 and proof_of_type_independent: "type_independent TYPE('a)"
 and proof_of_spatial_all: "spatial_all TYPE('a)"
end
