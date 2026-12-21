theory poly_sll_proof_auto
  imports poly_sll_goal "Strategy_poly_sll.poly_sll_strategy_proof"
begin

context
  fixes sreverse_x5f_safety_x5f_wit_x5f_1_type_st472 :: "'sreverse_x5f_safety_x5f_wit_x5f_1_st472 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_1_type_st472 :: "'sreverse_x5f_entail_x5f_wit_x5f_1_st472 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_2_type_soriginal_x5f_t472 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t472 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_2_type_sprocessed_x5f_t472 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t472 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_type_st472 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st472 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_3_type_st472 :: "'sreverse_x5f_entail_x5f_wit_x5f_3_st472 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_4_type_soriginal_x5f_t472 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t472 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_4_type_sprocessed_x5f_t472 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t472 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_type_st472 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st472 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_type_soriginal_x5f_t472 :: "'sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t472 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_type_sprocessed_x5f_t472 :: "'sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t472 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_type_st472 :: "'sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st472 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_type_st472 :: "'sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st472 itself"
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
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: poly_sll_goal.poly_sll_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("StructPredlist", "(poly_sll_def_h_program.StructPredlist poly_sll_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(poly_sll_def_h_program.UndefStructPredlist poly_sll_c_program.ProgramCEnv)"), ("StructPaddinglist", "poly_sll_def_h_program.StructPaddinglist"), ("zero_record_list", "poly_sll_def_h_program.zero_record_list"), ("make_record_list", "poly_sll_def_h_program.make_record_list"), ("list_data", "poly_sll_def_h_program.list_data"), ("list_next", "poly_sll_def_h_program.list_next")]\<close>

lemma proof_of_reverse_safety_wit_1 [poly_sll_goal_vc_proofs]: "vc.reverse_safety_wit_1 TYPE('sreverse_x5f_safety_x5f_wit_x5f_1_st472)"
  sorry

lemma proof_of_reverse_entail_wit_1 [poly_sll_goal_vc_proofs]: "vc.reverse_entail_wit_1 TYPE('sreverse_x5f_entail_x5f_wit_x5f_1_st472)"
  sorry

lemma proof_of_reverse_entail_wit_3 [poly_sll_goal_vc_proofs]: "vc.reverse_entail_wit_3 TYPE('sreverse_x5f_entail_x5f_wit_x5f_3_st472)"
  sorry

end

end
