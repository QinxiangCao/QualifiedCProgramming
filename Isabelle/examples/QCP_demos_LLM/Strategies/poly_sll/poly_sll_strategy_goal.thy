theory poly_sll_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "poly_sll_lib" "poly_sll_c_program"
begin

named_theorems poly_sll_strategy_goal_vc_proofs "Primary VC proofs"

locale poly_sll_strategy_goal_Operations = QCP32BE_Operations  + CEnv poly_sll_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> poly_sll_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredlist", "(poly_sll_def_h_program.StructPredlist poly_sll_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(poly_sll_def_h_program.UndefStructPredlist poly_sll_c_program.ProgramCEnv)"), ("StructPaddinglist", "poly_sll_def_h_program.StructPaddinglist"), ("zero_record_list", "poly_sll_def_h_program.zero_record_list"), ("make_record_list", "poly_sll_def_h_program.make_record_list"), ("list_data", "poly_sll_def_h_program.list_data"), ("list_next", "poly_sll_def_h_program.list_next")]\<close>

abbreviation poly_sll_strategy1 :: "'spoly_x5f_sll_x5f_strategy1_sA itself => bool" where
  "poly_sll_strategy1 TYPE('spoly_x5f_sll_x5f_strategy1_sA) \<equiv>
    (\<forall> sstoreA::(int => ('spoly_x5f_sll_x5f_strategy1_sA => FunAssertion.SL.model Model_L)). \<forall> sl::('spoly_x5f_sll_x5f_strategy1_sA list). \<forall> sx::int.
      ((TT &&
       (emp **
        ((sll (sstoreA) (sx) (sl))))) |--
      ((TT &&
        (\<lceil>(sll_para (sstoreA))\<rceil>\<^sub>p) && (emp **
        ((sll (sstoreA) (sx) (sl))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation poly_sll_strategy2 :: "'spoly_x5f_sll_x5f_strategy2_sA itself => bool" where
  "poly_sll_strategy2 TYPE('spoly_x5f_sll_x5f_strategy2_sA) \<equiv>
    (\<forall> sstoreA::(int => ('spoly_x5f_sll_x5f_strategy2_sA => FunAssertion.SL.model Model_L)). \<forall> sy::int. \<forall> sl::('spoly_x5f_sll_x5f_strategy2_sA list). \<forall> sx::int.
      ((TT &&
       (emp **
        ((sllseg (sstoreA) (sx) (sy) (sl))))) |--
      ((TT &&
        (\<lceil>(sll_para (sstoreA))\<rceil>\<^sub>p) && (emp **
        ((sllseg (sstoreA) (sx) (sy) (sl))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation poly_sll_strategy4 :: "'spoly_x5f_sll_x5f_strategy4_sA itself => bool" where
  "poly_sll_strategy4 TYPE('spoly_x5f_sll_x5f_strategy4_sA) \<equiv>
    (\<forall> sl::('spoly_x5f_sll_x5f_strategy4_sA list). \<forall> sstoreA::(int => ('spoly_x5f_sll_x5f_strategy4_sA => FunAssertion.SL.model Model_L)).
      ((TT &&
       (emp **
        ((sll (sstoreA) ((0::int)) (sl))))) |--
      ((TT &&
        (\<lceil>(sl = ([] :: ('spoly_x5f_sll_x5f_strategy4_sA list)))\<rceil>\<^sub>p) && (emp)) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation poly_sll_strategy5 :: "'spoly_x5f_sll_x5f_strategy5_sA itself => bool" where
  "poly_sll_strategy5 TYPE('spoly_x5f_sll_x5f_strategy5_sA) \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sl::('spoly_x5f_sll_x5f_strategy5_sA list).
      (ALL sstoreA::(int => ('spoly_x5f_sll_x5f_strategy5_sA => FunAssertion.SL.model Model_L)).
      (TT &&
        (\<lceil>(sl = ([] :: ('spoly_x5f_sll_x5f_strategy5_sA list)))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((sll (sstoreA) ((0::int)) (sl))))))))))"

abbreviation poly_sll_strategy16 :: "'spoly_x5f_sll_x5f_strategy16_sA itself => bool" where
  "poly_sll_strategy16 TYPE('spoly_x5f_sll_x5f_strategy16_sA) \<equiv>
    (\<forall> sp::int. \<forall> sx::'spoly_x5f_sll_x5f_strategy16_sA. \<forall> sstoreA::(int => ('spoly_x5f_sll_x5f_strategy16_sA => FunAssertion.SL.model Model_L)).
      ((TT &&
       (emp **
        ((sstoreA (sp) (sx))))) |--
      ((TT && (emp)) **
      ((ALL sy::'spoly_x5f_sll_x5f_strategy16_sA.
      (TT &&
        (\<lceil>(sx = sy)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((sstoreA (sp) (sy))))))))))"

abbreviation poly_sll_strategy17 :: "'spoly_x5f_sll_x5f_strategy17_sA itself => bool" where
  "poly_sll_strategy17 TYPE('spoly_x5f_sll_x5f_strategy17_sA) \<equiv>
    (\<forall> sl::('spoly_x5f_sll_x5f_strategy17_sA list). \<forall> sstoreA::(int => ('spoly_x5f_sll_x5f_strategy17_sA => FunAssertion.SL.model Model_L)). \<forall> sl0::('spoly_x5f_sll_x5f_strategy17_sA list). \<forall> sp::int.
      ((TT &&
       (emp **
        ((sllseg (sstoreA) (sp) (sp) (sl))) **
        ((sll (sstoreA) (sp) (sl0))))) |--
      ((TT &&
        (\<lceil>(sl = ([] :: ('spoly_x5f_sll_x5f_strategy17_sA list)))\<rceil>\<^sub>p) && (emp **
        ((sll (sstoreA) (sp) (sl0))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation poly_sll_strategy18 :: "'spoly_x5f_sll_x5f_strategy18_sA itself => bool" where
  "poly_sll_strategy18 TYPE('spoly_x5f_sll_x5f_strategy18_sA) \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sl::('spoly_x5f_sll_x5f_strategy18_sA list).
      (ALL sstoreA::(int => ('spoly_x5f_sll_x5f_strategy18_sA => FunAssertion.SL.model Model_L)).
      (ALL sl0::('spoly_x5f_sll_x5f_strategy18_sA list).
      (ALL sp::int.
      (TT &&
        (\<lceil>(sl = ([] :: ('spoly_x5f_sll_x5f_strategy18_sA list)))\<rceil>\<^sub>p) && (emp **
        ((sll (sstoreA) (sp) (sl0))))) -*
      (TT && (emp **
        ((sllseg (sstoreA) (sp) (sp) (sl))) **
        ((sll (sstoreA) (sp) (sl0))))))))))))"

abbreviation poly_sll_strategy19 :: "'spoly_x5f_sll_x5f_strategy19_sA itself => bool" where
  "poly_sll_strategy19 TYPE('spoly_x5f_sll_x5f_strategy19_sA) \<equiv>
    (\<forall> sstoreA::(int => ('spoly_x5f_sll_x5f_strategy19_sA => FunAssertion.SL.model Model_L)).
      ((TT &&
        (\<lceil>(sll_para (sstoreA))\<rceil>\<^sub>p) &&
       (emp)) |--
      ((TT && (emp)) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation poly_sll_strategy7 :: "'spoly_x5f_sll_x5f_strategy7_sA itself => bool" where
  "poly_sll_strategy7 TYPE('spoly_x5f_sll_x5f_strategy7_sA) \<equiv>
    (\<forall> sstoreA::(int => ('spoly_x5f_sll_x5f_strategy7_sA => FunAssertion.SL.model Model_L)). \<forall> sl0::('spoly_x5f_sll_x5f_strategy7_sA list). \<forall> sp::int.
      ((TT &&
       (emp **
        ((sll (sstoreA) (sp) (sl0))))) |--
      ((TT && (emp)) **
      ((ALL sl1::('spoly_x5f_sll_x5f_strategy7_sA list).
      (TT &&
        (\<lceil>(sl0 = sl1)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((sll (sstoreA) (sp) (sl1))))))))))"

abbreviation poly_sll_strategy10 :: "'spoly_x5f_sll_x5f_strategy10_sA itself => bool" where
  "poly_sll_strategy10 TYPE('spoly_x5f_sll_x5f_strategy10_sA) \<equiv>
    (\<forall> sstoreA::(int => ('spoly_x5f_sll_x5f_strategy10_sA => FunAssertion.SL.model Model_L)). \<forall> sl::('spoly_x5f_sll_x5f_strategy10_sA list). \<forall> sx::'spoly_x5f_sll_x5f_strategy10_sA. \<forall> sp::int.
      ((TT &&
       (emp **
        ((sll (sstoreA) (sp) (((#) (sx) (sl) :: ('spoly_x5f_sll_x5f_strategy10_sA list))))))) |--
      ((EX sy::int.
      (EX sh::int.
      (TT && (emp **
        ((poly_store FET_ptr ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''data'')) (sh))) **
        ((sstoreA (sh) (sx))) **
        ((poly_store FET_ptr ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''next'')) (sy))) **
        ((sll (sstoreA) (sy) (sl))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))))"

abbreviation poly_sll_strategy11 :: "'spoly_x5f_sll_x5f_strategy11_sA itself => bool" where
  "poly_sll_strategy11 TYPE('spoly_x5f_sll_x5f_strategy11_sA) \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sp::int.
      (ALL sh::int.
      (ALL sx::'spoly_x5f_sll_x5f_strategy11_sA.
      (ALL sstoreA::(int => ('spoly_x5f_sll_x5f_strategy11_sA => FunAssertion.SL.model Model_L)).
      (ALL sl::('spoly_x5f_sll_x5f_strategy11_sA list).
      (ALL sy::int.
      (TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p) && (emp **
        ((poly_store FET_ptr ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''data'')) (sh))) **
        ((sstoreA (sh) (sx))) **
        ((poly_store FET_ptr ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''next'')) (sy))) **
        ((sll (sstoreA) (sy) (sl))))) -*
      (TT && (emp **
        ((sll (sstoreA) (sp) (((#) (sx) (sl) :: ('spoly_x5f_sll_x5f_strategy11_sA list))))))))))))))))"

abbreviation poly_sll_strategy12 :: "'spoly_x5f_sll_x5f_strategy12_sA itself => bool" where
  "poly_sll_strategy12 TYPE('spoly_x5f_sll_x5f_strategy12_sA) \<equiv>
    (\<forall> sstoreA::(int => ('spoly_x5f_sll_x5f_strategy12_sA => FunAssertion.SL.model Model_L)). \<forall> sq::int. \<forall> sl0::('spoly_x5f_sll_x5f_strategy12_sA list). \<forall> sp::int.
      ((TT &&
       (emp **
        ((sllseg (sstoreA) (sp) (sq) (sl0))))) |--
      ((TT && (emp)) **
      ((ALL sl1::('spoly_x5f_sll_x5f_strategy12_sA list).
      (ALL sl2::('spoly_x5f_sll_x5f_strategy12_sA list).
      (TT &&
        (\<lceil>(sl1 = ((@) (sl0) (sl2) :: ('spoly_x5f_sll_x5f_strategy12_sA list)))\<rceil>\<^sub>p) && (emp **
        ((sll (sstoreA) (sq) (sl2))))) -*
      (TT && (emp **
        ((sll (sstoreA) (sp) (sl1)))))))))))"

abbreviation poly_sll_strategy8 :: "'spoly_x5f_sll_x5f_strategy8_sA itself => bool" where
  "poly_sll_strategy8 TYPE('spoly_x5f_sll_x5f_strategy8_sA) \<equiv>
    (\<forall> sp::int. \<forall> sl::('spoly_x5f_sll_x5f_strategy8_sA list). \<forall> sstoreA::(int => ('spoly_x5f_sll_x5f_strategy8_sA => FunAssertion.SL.model Model_L)).
      ((TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) &&
       (emp **
        ((sll (sstoreA) (sp) (sl))))) |--
      ((EX sx::'spoly_x5f_sll_x5f_strategy8_sA.
      (EX sl0::('spoly_x5f_sll_x5f_strategy8_sA list).
      (TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) &&
        (\<lceil>(sl = ((#) (sx) (sl0) :: ('spoly_x5f_sll_x5f_strategy8_sA list)))\<rceil>\<^sub>p) && (emp **
        ((sll (sstoreA) (sp) (((#) (sx) (sl0) :: ('spoly_x5f_sll_x5f_strategy8_sA list))))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))))"

abbreviation poly_sll_strategy9 :: "'spoly_x5f_sll_x5f_strategy9_sA itself => bool" where
  "poly_sll_strategy9 TYPE('spoly_x5f_sll_x5f_strategy9_sA) \<equiv>
    (\<forall> sp::int.
      ((TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) &&
       (emp)) |--
      ((TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) && (emp)) **
      ((ALL sl::('spoly_x5f_sll_x5f_strategy9_sA list).
      (ALL sx::'spoly_x5f_sll_x5f_strategy9_sA.
      (ALL sl0::('spoly_x5f_sll_x5f_strategy9_sA list).
      (ALL sstoreA::(int => ('spoly_x5f_sll_x5f_strategy9_sA => FunAssertion.SL.model Model_L)).
      (TT &&
        (\<lceil>(sl = ((#) (sx) (sl0) :: ('spoly_x5f_sll_x5f_strategy9_sA list)))\<rceil>\<^sub>p) && (emp **
        ((sll (sstoreA) (sp) (((#) (sx) (sl0) :: ('spoly_x5f_sll_x5f_strategy9_sA list))))))) -*
      (TT && (emp **
        ((sll (sstoreA) (sp) (sl)))))))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["(@)", "(#)", "[]", "sllseg", "sll_para", "sll"]\<close>

end

locale poly_sll_Strategy_Correct = QCP32BE_Rules  + poly_sll_strategy_goal_Operations 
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
+
  assumes proof_of_poly_sll_strategy1: "poly_sll_strategy1 TYPE('spoly_x5f_sll_x5f_strategy1_sA)"
  and proof_of_poly_sll_strategy2: "poly_sll_strategy2 TYPE('spoly_x5f_sll_x5f_strategy2_sA)"
  and proof_of_poly_sll_strategy4: "poly_sll_strategy4 TYPE('spoly_x5f_sll_x5f_strategy4_sA)"
  and proof_of_poly_sll_strategy5: "poly_sll_strategy5 TYPE('spoly_x5f_sll_x5f_strategy5_sA)"
  and proof_of_poly_sll_strategy16: "poly_sll_strategy16 TYPE('spoly_x5f_sll_x5f_strategy16_sA)"
  and proof_of_poly_sll_strategy17: "poly_sll_strategy17 TYPE('spoly_x5f_sll_x5f_strategy17_sA)"
  and proof_of_poly_sll_strategy18: "poly_sll_strategy18 TYPE('spoly_x5f_sll_x5f_strategy18_sA)"
  and proof_of_poly_sll_strategy19: "poly_sll_strategy19 TYPE('spoly_x5f_sll_x5f_strategy19_sA)"
  and proof_of_poly_sll_strategy7: "poly_sll_strategy7 TYPE('spoly_x5f_sll_x5f_strategy7_sA)"
  and proof_of_poly_sll_strategy10: "poly_sll_strategy10 TYPE('spoly_x5f_sll_x5f_strategy10_sA)"
  and proof_of_poly_sll_strategy11: "poly_sll_strategy11 TYPE('spoly_x5f_sll_x5f_strategy11_sA)"
  and proof_of_poly_sll_strategy12: "poly_sll_strategy12 TYPE('spoly_x5f_sll_x5f_strategy12_sA)"
  and proof_of_poly_sll_strategy8: "poly_sll_strategy8 TYPE('spoly_x5f_sll_x5f_strategy8_sA)"
  and proof_of_poly_sll_strategy9: "poly_sll_strategy9 TYPE('spoly_x5f_sll_x5f_strategy9_sA)"

end
