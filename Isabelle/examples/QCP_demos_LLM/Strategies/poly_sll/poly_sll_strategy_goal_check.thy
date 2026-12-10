theory poly_sll_strategy_goal_check
  imports poly_sll_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
  for spoly_x5f_sll_x5f_strategy1_type_sA :: "'spoly_x5f_sll_x5f_strategy1_sA itself"
    and spoly_x5f_sll_x5f_strategy2_type_sA :: "'spoly_x5f_sll_x5f_strategy2_sA itself"
    and spoly_x5f_sll_x5f_strategy4_type_sA :: "'spoly_x5f_sll_x5f_strategy4_sA itself"
    and spoly_x5f_sll_x5f_strategy5_type_sA :: "'spoly_x5f_sll_x5f_strategy5_sA itself"
    and spoly_x5f_sll_x5f_strategy16_type_sA :: "'spoly_x5f_sll_x5f_strategy16_sA itself"
    and spoly_x5f_sll_x5f_strategy17_type_sA :: "'spoly_x5f_sll_x5f_strategy17_sA itself"
    and spoly_x5f_sll_x5f_strategy18_type_sA :: "'spoly_x5f_sll_x5f_strategy18_sA itself"
    and spoly_x5f_sll_x5f_strategy19_type_sA :: "'spoly_x5f_sll_x5f_strategy19_sA itself"
    and spoly_x5f_sll_x5f_strategy7_type_sA :: "'spoly_x5f_sll_x5f_strategy7_sA itself"
    and spoly_x5f_sll_x5f_strategy10_type_sA :: "'spoly_x5f_sll_x5f_strategy10_sA itself"
    and spoly_x5f_sll_x5f_strategy11_type_sA :: "'spoly_x5f_sll_x5f_strategy11_sA itself"
    and spoly_x5f_sll_x5f_strategy12_type_sA :: "'spoly_x5f_sll_x5f_strategy12_sA itself"
    and spoly_x5f_sll_x5f_strategy8_type_sA :: "'spoly_x5f_sll_x5f_strategy8_sA itself"
    and spoly_x5f_sll_x5f_strategy9_type_sA :: "'spoly_x5f_sll_x5f_strategy9_sA itself"
begin
sublocale verified: poly_sll_strategy_goal.poly_sll_Strategy_Correct  "TYPE('spoly_x5f_sll_x5f_strategy1_sA)" "TYPE('spoly_x5f_sll_x5f_strategy2_sA)" "TYPE('spoly_x5f_sll_x5f_strategy4_sA)" "TYPE('spoly_x5f_sll_x5f_strategy5_sA)" "TYPE('spoly_x5f_sll_x5f_strategy16_sA)" "TYPE('spoly_x5f_sll_x5f_strategy17_sA)" "TYPE('spoly_x5f_sll_x5f_strategy18_sA)" "TYPE('spoly_x5f_sll_x5f_strategy19_sA)" "TYPE('spoly_x5f_sll_x5f_strategy7_sA)" "TYPE('spoly_x5f_sll_x5f_strategy10_sA)" "TYPE('spoly_x5f_sll_x5f_strategy11_sA)" "TYPE('spoly_x5f_sll_x5f_strategy12_sA)" "TYPE('spoly_x5f_sll_x5f_strategy8_sA)" "TYPE('spoly_x5f_sll_x5f_strategy9_sA)"
  by unfold_locales
    (rule poly_sll_strategy_goal_vc_proofs)+
end

end
