theory poly_sll_goal_check
  imports poly_sll_proof_auto poly_sll_proof_manual "Strategy_poly_sll.poly_sll_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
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
begin
sublocale verified: poly_sll_goal.VC_Correct  "TYPE('sreverse_x5f_safety_x5f_wit_x5f_1_st422)" "TYPE('sreverse_x5f_entail_x5f_wit_x5f_1_st422)" "TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422)" "TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t422)" "TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st422)" "TYPE('sreverse_x5f_entail_x5f_wit_x5f_3_st422)" "TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422)" "TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422)" "TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422)" "TYPE('sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422)" "TYPE('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422)" "TYPE('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422)" "TYPE('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st422)" "TYPE('spoly_x5f_sll_x5f_strategy9_sA)" "TYPE('spoly_x5f_sll_x5f_strategy8_sA)" "TYPE('spoly_x5f_sll_x5f_strategy12_sA)" "TYPE('spoly_x5f_sll_x5f_strategy11_sA)" "TYPE('spoly_x5f_sll_x5f_strategy10_sA)" "TYPE('spoly_x5f_sll_x5f_strategy7_sA)" "TYPE('spoly_x5f_sll_x5f_strategy19_sA)" "TYPE('spoly_x5f_sll_x5f_strategy18_sA)" "TYPE('spoly_x5f_sll_x5f_strategy17_sA)" "TYPE('spoly_x5f_sll_x5f_strategy16_sA)" "TYPE('spoly_x5f_sll_x5f_strategy5_sA)" "TYPE('spoly_x5f_sll_x5f_strategy4_sA)" "TYPE('spoly_x5f_sll_x5f_strategy2_sA)" "TYPE('spoly_x5f_sll_x5f_strategy1_sA)"
  by unfold_locales
    (rule poly_sll_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
