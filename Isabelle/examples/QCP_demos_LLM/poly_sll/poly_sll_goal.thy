theory poly_sll_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_poly_sll.poly_sll_lib" "Strategy_poly_sll.poly_sll_strategy_goal"
begin

named_theorems poly_sll_goal_vc_proofs "Primary VC proofs"

locale poly_sll_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation reverse_safety_wit_1 :: "'sreverse_x5f_safety_x5f_wit_x5f_1_st422 itself => bool" where
  "reverse_safety_wit_1 TYPE('sreverse_x5f_safety_x5f_wit_x5f_1_st422) \<equiv>
    (\<forall> (storeA::(int => ('sreverse_x5f_safety_x5f_wit_x5f_1_st422 => FunAssertion.SL.model Model_L))) (l::('sreverse_x5f_safety_x5f_wit_x5f_1_st422 list)) (p::int).
      ((  (&(''w'') # PTR |->_)
  ** (&(''p'') # PTR |-> p)
  ** (sll storeA p l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p)))"

abbreviation reverse_entail_wit_1 :: "'sreverse_x5f_entail_x5f_wit_x5f_1_st422 itself => bool" where
  "reverse_entail_wit_1 TYPE('sreverse_x5f_entail_x5f_wit_x5f_1_st422) \<equiv>
    (\<forall> (storeA::(int => ('sreverse_x5f_entail_x5f_wit_x5f_1_st422 => FunAssertion.SL.model Model_L))) (l::('sreverse_x5f_entail_x5f_wit_x5f_1_st422 list)) (p::int).
      ((  (sll storeA p l)) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>(p = p)\<rceil>\<^sub>p
  &&  (sll storeA (0::int) ([] :: 'sreverse_x5f_entail_x5f_wit_x5f_1_st422 list))
  ** (sll storeA p l))))"

abbreviation reverse_entail_wit_2 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422 itself => 'sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t422 itself => bool" where
  "reverse_entail_wit_2 TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422) TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t422) \<equiv>
    (
(\<forall> (storeA::(int => ('sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422 => FunAssertion.SL.model Model_L))) (l::('sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422 list)) (p::int) (w::int) (v::int).
      ((w = 0) \<longrightarrow>
      (v = p) \<longrightarrow>
      ((  (sll storeA w ([] :: 'sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422 list))
  ** (sll storeA v l)) |-- (  EX l1::('sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422 list). EX l2::('sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422 list).
  \<lceil>(l = ((rev l1 :: ('sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422 list)) @ l2))\<rceil>\<^sub>p
  &&  (sll storeA w l1)
  ** (sll storeA v l2)))))) \<or>
(
(\<forall> (l::('sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t422 list)) (p::int) (w::int) (v::int).
      ((w = 0) \<longrightarrow>
      (v = p) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(l = ((rev ([] :: 'sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t422 list) :: ('sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t422 list)) @ l))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_entail_wit_2_split_goal_1 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st422 itself => bool" where
  "reverse_entail_wit_2_split_goal_1 TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st422) \<equiv>
    (\<forall> (l::('sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st422 list)) (p::int) (w::int) (v::int).
      ((w = 0) \<longrightarrow>
      (v = p) \<longrightarrow>
      (l = ((rev ([] :: 'sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st422 list) :: ('sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st422 list)) @ l))))"

abbreviation reverse_entail_wit_3 :: "'sreverse_x5f_entail_x5f_wit_x5f_3_st422 itself => bool" where
  "reverse_entail_wit_3 TYPE('sreverse_x5f_entail_x5f_wit_x5f_3_st422) \<equiv>
    (\<forall> (storeA::(int => ('sreverse_x5f_entail_x5f_wit_x5f_3_st422 => FunAssertion.SL.model Model_L))) (l::('sreverse_x5f_entail_x5f_wit_x5f_3_st422 list)) (l1::('sreverse_x5f_entail_x5f_wit_x5f_3_st422 list)) (l2::('sreverse_x5f_entail_x5f_wit_x5f_3_st422 list)) (w::int) (v::int).
      ((l = ((rev l1 :: ('sreverse_x5f_entail_x5f_wit_x5f_3_st422 list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      ((  (sll storeA w l1)
  ** (sll storeA v l2)) |-- (  EX l1_2::('sreverse_x5f_entail_x5f_wit_x5f_3_st422 list). EX l2_2::('sreverse_x5f_entail_x5f_wit_x5f_3_st422 list). EX x::'sreverse_x5f_entail_x5f_wit_x5f_3_st422. EX xs::('sreverse_x5f_entail_x5f_wit_x5f_3_st422 list). EX vnext::int. EX vdata::int.
  \<lceil>(l = ((rev l1_2 :: ('sreverse_x5f_entail_x5f_wit_x5f_3_st422 list)) @ l2_2))\<rceil>\<^sub>p &&
  \<lceil>(v ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l2_2 = (x # xs))\<rceil>\<^sub>p
  &&  (sll storeA w l1_2)
  ** (&(v # ''list'' ->ₛ ''data'') # PTR |-> vdata)
  ** (storeA vdata x)
  ** (&(v # ''list'' ->ₛ ''next'') # PTR |-> vnext)
  ** (sll storeA vnext xs)))))"

abbreviation reverse_entail_wit_4 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 itself => 'sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422 itself => bool" where
  "reverse_entail_wit_4 TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422) TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422) \<equiv>
    (
(\<forall> (storeA::(int => ('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 => FunAssertion.SL.model Model_L))) (l::('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 list)) (l1::('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 list)) (l2::('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 list)) (x::'sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422) (xs::('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 list)) (vnext::int) (vdata::int) (v::int) (w::int).
      ((l = ((rev l1 :: ('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (x # xs)) \<longrightarrow>
      ((  (sll storeA w l1)
  ** (&(v # ''list'' ->ₛ ''data'') # PTR |-> vdata)
  ** (storeA vdata x)
  ** (&(v # ''list'' ->ₛ ''next'') # PTR |-> w)
  ** (sll storeA vnext xs)) |-- (  EX l1_2::('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 list). EX l2_2::('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 list).
  \<lceil>(l = ((rev l1_2 :: ('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 list)) @ l2_2))\<rceil>\<^sub>p
  &&  (sll storeA v l1_2)
  ** (sll storeA vnext l2_2)))))) \<or>
(
(\<forall> (l::('sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422 list)) (l1::('sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422 list)) (l2::('sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422 list)) (x::'sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422) (xs::('sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422 list)) (v::int).
      ((l = ((rev l1 :: ('sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422 list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (x # xs)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(l = ((rev (x # l1) :: ('sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422 list)) @ xs))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_entail_wit_4_split_goal_1 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422 itself => bool" where
  "reverse_entail_wit_4_split_goal_1 TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422) \<equiv>
    (\<forall> (l::('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422 list)) (l1::('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422 list)) (l2::('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422 list)) (x::'sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422) (xs::('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422 list)) (v::int).
      ((l = ((rev l1 :: ('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422 list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (x # xs)) \<longrightarrow>
      (l = ((rev (x # l1) :: ('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422 list)) @ xs))))"

abbreviation reverse_return_wit_1 :: "'sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422 itself => 'sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422 itself => bool" where
  "reverse_return_wit_1 TYPE('sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422) TYPE('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422) \<equiv>
    (
(\<forall> (storeA::(int => ('sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422 => FunAssertion.SL.model Model_L))) (l::('sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422 list)) (l1::('sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422 list)) (l2::('sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422 list)) (w::int) (v::int).
      ((l = ((rev l1 :: ('sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422 list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll storeA w l1)
  ** (sll storeA v l2)) |-- (  (sll storeA w (rev l :: ('sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422 list)))))))) \<or>
(
(\<forall> (storeA::(int => ('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422 => FunAssertion.SL.model Model_L))) (l::('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422 list)) (l1::('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422 list)) (l2::('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422 list)) (v::int).
      ((l = ((rev l1 :: ('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422 list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll storeA v l2)) |-- (  \<lceil>(l1 = (rev l :: ('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422 list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_return_wit_1_split_goal_1 :: "'sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422 itself => bool" where
  "reverse_return_wit_1_split_goal_1 TYPE('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422) \<equiv>
    (\<forall> (storeA::(int => ('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422 => FunAssertion.SL.model Model_L))) (l::('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422 list)) (l1::('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422 list)) (l2::('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422 list)) (v::int).
      ((l = ((rev l1 :: ('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422 list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll storeA v l2)) |-- (  \<lceil>(l1 = (rev l :: ('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422 list)))\<rceil>\<^sub>p))))"

abbreviation reverse_return_wit_1_split_goal_spatial :: "'sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st422 itself => bool" where
  "reverse_return_wit_1_split_goal_spatial TYPE('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st422) \<equiv>
    (\<forall> (storeA::(int => ('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st422 => FunAssertion.SL.model Model_L))) (l::('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st422 list)) (l1::('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st422 list)) (l2::('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st422 list)) (v::int).
      ((l = ((rev l1 :: ('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st422 list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll storeA v l2)) |-- (  TT && emp ))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["rev", "(@)", "(#)", "[]", "sllseg", "sll_para", "sll"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + poly_sll_goal_Operations  + poly_sll_strategy_goal.poly_sll_Strategy_Correct   "TYPE('spoly_x5f_sll_x5f_strategy1_sA)" "TYPE('spoly_x5f_sll_x5f_strategy2_sA)" "TYPE('spoly_x5f_sll_x5f_strategy4_sA)" "TYPE('spoly_x5f_sll_x5f_strategy5_sA)" "TYPE('spoly_x5f_sll_x5f_strategy16_sA)" "TYPE('spoly_x5f_sll_x5f_strategy17_sA)" "TYPE('spoly_x5f_sll_x5f_strategy18_sA)" "TYPE('spoly_x5f_sll_x5f_strategy19_sA)" "TYPE('spoly_x5f_sll_x5f_strategy7_sA)" "TYPE('spoly_x5f_sll_x5f_strategy10_sA)" "TYPE('spoly_x5f_sll_x5f_strategy11_sA)" "TYPE('spoly_x5f_sll_x5f_strategy12_sA)" "TYPE('spoly_x5f_sll_x5f_strategy8_sA)" "TYPE('spoly_x5f_sll_x5f_strategy9_sA)"
  for sreverse_x5f_safety_x5f_wit_x5f_1_type_st422 :: "'sreverse_x5f_safety_x5f_wit_x5f_1_st422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_1_type_st422 :: "'sreverse_x5f_entail_x5f_wit_x5f_1_st422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_2_type_soriginal_x5f_t422 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_2_type_sprocessed_x5f_t422 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_type_st422 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_3_type_st422 :: "'sreverse_x5f_entail_x5f_wit_x5f_3_st422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_4_type_soriginal_x5f_t422 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_4_type_sprocessed_x5f_t422 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_type_st422 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_type_soriginal_x5f_t422 :: "'sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_type_sprocessed_x5f_t422 :: "'sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_type_st422 :: "'sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_type_st422 :: "'sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st422 itself"
    and spoly_x5f_sll_x5f_strategy9_type_sA :: "'spoly_x5f_sll_x5f_strategy9_sA itself"
    and spoly_x5f_sll_x5f_strategy8_type_sA :: "'spoly_x5f_sll_x5f_strategy8_sA itself"
    and spoly_x5f_sll_x5f_strategy12_type_sA :: "'spoly_x5f_sll_x5f_strategy12_sA itself"
    and spoly_x5f_sll_x5f_strategy11_type_sA :: "'spoly_x5f_sll_x5f_strategy11_sA itself"
    and spoly_x5f_sll_x5f_strategy10_type_sA :: "'spoly_x5f_sll_x5f_strategy10_sA itself"
    and spoly_x5f_sll_x5f_strategy7_type_sA :: "'spoly_x5f_sll_x5f_strategy7_sA itself"
    and spoly_x5f_sll_x5f_strategy19_type_sA :: "'spoly_x5f_sll_x5f_strategy19_sA itself"
    and spoly_x5f_sll_x5f_strategy18_type_sA :: "'spoly_x5f_sll_x5f_strategy18_sA itself"
    and spoly_x5f_sll_x5f_strategy17_type_sA :: "'spoly_x5f_sll_x5f_strategy17_sA itself"
    and spoly_x5f_sll_x5f_strategy16_type_sA :: "'spoly_x5f_sll_x5f_strategy16_sA itself"
    and spoly_x5f_sll_x5f_strategy5_type_sA :: "'spoly_x5f_sll_x5f_strategy5_sA itself"
    and spoly_x5f_sll_x5f_strategy4_type_sA :: "'spoly_x5f_sll_x5f_strategy4_sA itself"
    and spoly_x5f_sll_x5f_strategy2_type_sA :: "'spoly_x5f_sll_x5f_strategy2_sA itself"
    and spoly_x5f_sll_x5f_strategy1_type_sA :: "'spoly_x5f_sll_x5f_strategy1_sA itself"
+
  assumes proof_of_reverse_safety_wit_1: "reverse_safety_wit_1 TYPE('sreverse_x5f_safety_x5f_wit_x5f_1_st422)"
  and proof_of_reverse_entail_wit_1: "reverse_entail_wit_1 TYPE('sreverse_x5f_entail_x5f_wit_x5f_1_st422)"
  and proof_of_reverse_entail_wit_2: "reverse_entail_wit_2 TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422) TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t422)"
  and proof_of_reverse_entail_wit_3: "reverse_entail_wit_3 TYPE('sreverse_x5f_entail_x5f_wit_x5f_3_st422)"
  and proof_of_reverse_entail_wit_4: "reverse_entail_wit_4 TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422) TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422)"
  and proof_of_reverse_return_wit_1: "reverse_return_wit_1 TYPE('sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422) TYPE('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422)"

end
