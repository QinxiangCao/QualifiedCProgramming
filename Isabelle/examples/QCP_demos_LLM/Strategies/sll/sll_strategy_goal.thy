theory sll_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "sll_lib" "sll_c_program"
begin

named_theorems sll_strategy_goal_vc_proofs "Primary VC proofs"

locale sll_strategy_goal_Operations = QCP32BE_Operations  + CEnv sll_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> sll_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredlist", "(sll_def_h_program.StructPredlist sll_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(sll_def_h_program.UndefStructPredlist sll_c_program.ProgramCEnv)"), ("StructPaddinglist", "sll_def_h_program.StructPaddinglist"), ("zero_record_list", "sll_def_h_program.zero_record_list"), ("make_record_list", "sll_def_h_program.make_record_list"), ("list_data", "sll_def_h_program.list_data"), ("list_next", "sll_def_h_program.list_next")]\<close>

abbreviation sll_strategy3 :: "bool" where
  "sll_strategy3 \<equiv>
    (\<forall> sp::int.
      ((TT &&
       (emp **
        ((sll (sp) (([] :: (int list))))))) |--
      ((TT &&
        (\<lceil>(sp = 0)\<rceil>\<^sub>p) && (emp)) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation sll_strategy4 :: "bool" where
  "sll_strategy4 \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sp::int.
      (TT &&
        (\<lceil>(sp = 0)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((sll (sp) (([] :: (int list)))))))))))"

abbreviation sll_strategy5 :: "bool" where
  "sll_strategy5 \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sl::(int list).
      (TT &&
        (\<lceil>(sl = ([] :: (int list)))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((sll ((0::int)) (sl)))))))))"

abbreviation sll_strategy6 :: "bool" where
  "sll_strategy6 \<equiv>
    (\<forall> sp sx0::int. \<forall> sl0::(int list).
      ((TT &&
       (emp **
        ((sll (sp) (((#) (sx0) (sl0) :: (int list))))))) |--
      ((TT && (emp)) **
      ((ALL sl1::(int list).
      (ALL sx1::int.
      (TT &&
        (\<lceil>(sx0 = sx1)\<rceil>\<^sub>p) &&
        (\<lceil>(sl0 = sl1)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((sll (sp) (((#) (sx1) (sl1) :: (int list)))))))))))))"

abbreviation sll_strategy21 :: "bool" where
  "sll_strategy21 \<equiv>
    (\<forall> sp::int. \<forall> sl::(int list).
      ((TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) &&
       (emp **
        ((sll (sp) (sl))))) |--
      ((EX sd::int.
      (EX sq::int.
      (EX sl0::(int list).
      (TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) &&
        (\<lceil>(sl = ((#) (sd) (sl0) :: (int list)))\<rceil>\<^sub>p) && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''data'')) (sd))) **
        ((poly_store FET_ptr ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''next'')) (sq))) **
        ((sll (sq) (sl0))))) **
      ((TT && (emp)) -*
      (TT && (emp)))))))))"

abbreviation sll_strategy22 :: "bool" where
  "sll_strategy22 \<equiv>
    (\<forall> sp::int. \<forall> sl0::(int list). \<forall> sd sq::int.
      ((TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) &&
       (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''data'')) (sd))) **
        ((poly_store FET_ptr ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''next'')) (sq))) **
        ((sll (sq) (sl0))))) |--
      ((EX sl::(int list).
      (TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) &&
        (\<lceil>(sl = ((#) (sd) (sl0) :: (int list)))\<rceil>\<^sub>p) && (emp **
        ((sll (sp) (sl))))) **
      ((TT && (emp)) -*
      (TT && (emp)))))))"

abbreviation sll_strategy14 :: "bool" where
  "sll_strategy14 \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sl::(int list).
      (ALL sp::int.
      (ALL sl0::(int list).
      (TT &&
        (\<lceil>(sl = ([] :: (int list)))\<rceil>\<^sub>p) && (emp **
        ((sll (sp) (sl0))))) -*
      (TT && (emp **
        ((sllseg (sp) (sp) (sl))) **
        ((sll (sp) (sl0)))))))))))"

abbreviation sll_strategy15 :: "bool" where
  "sll_strategy15 \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sl::(int list).
      (ALL sh::int.
      (ALL sp::int.
      (TT &&
        (\<lceil>(sl = ([] :: (int list)))\<rceil>\<^sub>p) && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''data'')) (sh))))) -*
      (TT && (emp **
        ((sllseg (sp) (sp) (sl))) **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''data'')) (sh)))))))))))"

abbreviation sll_strategy16 :: "bool" where
  "sll_strategy16 \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sl::(int list).
      (ALL sq::int.
      (ALL sp::int.
      (TT &&
        (\<lceil>(sl = ([] :: (int list)))\<rceil>\<^sub>p) && (emp **
        ((poly_store FET_ptr (sp) (sq))))) -*
      (TT && (emp **
        ((sllbseg (sp) (sp) (sl))) **
        ((poly_store FET_ptr (sp) (sq)))))))))))"

abbreviation sll_strategy17 :: "bool" where
  "sll_strategy17 \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sty::front_end_type.
      (ALL sl::(int list).
      (ALL sp::int.
      (TT &&
        (\<lceil>(sl = ([] :: (int list)))\<rceil>\<^sub>p) && (emp **
        ((poly_undef_store sty (sp))))) -*
      (TT && (emp **
        ((sllbseg (sp) (sp) (sl))) **
        ((poly_undef_store sty (sp)))))))))))"

abbreviation sll_strategy18 :: "bool" where
  "sll_strategy18 \<equiv>
    (\<forall> sl1::(int list). \<forall> sp sv1 sq::int.
      ((TT &&
       (emp **
        ((sllbseg (sp) (sq) (sl1))) **
        ((poly_store FET_ptr (sq) (sv1))))) |--
      ((TT && (emp **
        ((poly_store FET_ptr (sq) (sv1))))) **
      ((ALL sl2::(int list).
      (ALL sv2::int.
      (TT &&
        (\<lceil>(sl1 = sl2)\<rceil>\<^sub>p) && (emp **
        ((poly_store FET_ptr (sq) (sv2))))) -*
      (TT && (emp **
        ((sllbseg (sp) (sq) (sl2))) **
        ((poly_store FET_ptr (sq) (sv2)))))))))))"

abbreviation sll_strategy19 :: "bool" where
  "sll_strategy19 \<equiv>
    (\<forall> sty::front_end_type. \<forall> sl1::(int list). \<forall> sp sq::int.
      ((TT &&
       (emp **
        ((sllbseg (sp) (sq) (sl1))) **
        ((poly_undef_store sty (sq))))) |--
      ((TT && (emp **
        ((poly_undef_store sty (sq))))) **
      ((ALL sl2::(int list).
      (ALL sr::int.
      (TT &&
        (\<lceil>(sq = sr)\<rceil>\<^sub>p) &&
        (\<lceil>(sl1 = sl2)\<rceil>\<^sub>p) && (emp **
        ((poly_undef_store sty (sr))))) -*
      (TT && (emp **
        ((sllbseg (sp) (sr) (sl2))) **
        ((poly_undef_store sty (sr)))))))))))"

abbreviation sll_strategy20 :: "bool" where
  "sll_strategy20 \<equiv>
    (\<forall> sp::int.
      ((TT &&
        (\<lceil>(sp = 0)\<rceil>\<^sub>p || \<lceil>(0 = sp)\<rceil>\<^sub>p) &&
       (emp)) |--
      ((TT &&
        (\<lceil>(sp = 0)\<rceil>\<^sub>p || \<lceil>(0 = sp)\<rceil>\<^sub>p) && (emp)) **
      ((ALL sl::(int list).
      (TT &&
        (\<lceil>(sl = ([] :: (int list)))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((sll (sp) (sl))))))))))"

abbreviation sll_strategy7 :: "bool" where
  "sll_strategy7 \<equiv>
    (\<forall> sp::int. \<forall> sl0::(int list).
      ((TT &&
       (emp **
        ((sll (sp) (sl0))))) |--
      ((TT && (emp)) **
      ((ALL sl1::(int list).
      (TT &&
        (\<lceil>(sl0 = sl1)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((sll (sp) (sl1))))))))))"

abbreviation sll_strategy10 :: "bool" where
  "sll_strategy10 \<equiv>
    (\<forall> sp sx::int. \<forall> sl::(int list).
      ((TT &&
       (emp **
        ((sll (sp) (((#) (sx) (sl) :: (int list))))))) |--
      ((EX sy::int.
      (TT && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''data'')) (sx))) **
        ((poly_store FET_ptr ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''next'')) (sy))) **
        ((sll (sy) (sl))))) **
      ((TT && (emp)) -*
      (TT && (emp)))))))"

abbreviation sll_strategy11 :: "bool" where
  "sll_strategy11 \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sp::int.
      (ALL sx::int.
      (ALL sy::int.
      (ALL sl::(int list).
      (TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p) && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''data'')) (sx))) **
        ((poly_store FET_ptr ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''next'')) (sy))) **
        ((sll (sy) (sl))))) -*
      (TT && (emp **
        ((sll (sp) (((#) (sx) (sl) :: (int list))))))))))))))"

abbreviation sll_strategy8 :: "bool" where
  "sll_strategy8 \<equiv>
    (\<forall> sp::int. \<forall> sl::(int list).
      ((TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) &&
       (emp **
        ((sll (sp) (sl))))) |--
      ((EX sx::int.
      (EX sl0::(int list).
      (TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) &&
        (\<lceil>(sl = ((#) (sx) (sl0) :: (int list)))\<rceil>\<^sub>p) && (emp **
        ((sll (sp) (((#) (sx) (sl0) :: (int list))))))) **
      ((ALL sq::int.
      (TT && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''data'')) (sq)) || (poly_store FET_ptr ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''next'')) (sq))))) -*
      (TT && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''data'')) (sq)) || (poly_store FET_ptr ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''list'')) ''next'')) (sq))))))))))))"

abbreviation sll_strategy9 :: "bool" where
  "sll_strategy9 \<equiv>
    (\<forall> sp::int.
      ((TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) &&
       (emp)) |--
      ((TT &&
        (\<lceil>(sp \<noteq> 0)\<rceil>\<^sub>p || \<lceil>(0 \<noteq> sp)\<rceil>\<^sub>p) && (emp)) **
      ((ALL sl::(int list).
      (ALL sx::int.
      (ALL sl0::(int list).
      (TT &&
        (\<lceil>(sl = ((#) (sx) (sl0) :: (int list)))\<rceil>\<^sub>p) && (emp **
        ((sll (sp) (((#) (sx) (sl0) :: (int list))))))) -*
      (TT && (emp **
        ((sll (sp) (sl))))))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["sllbseg", "sllseg", "(#)", "[]", "sll"]\<close>

end

locale sll_Strategy_Correct = QCP32BE_Rules  + sll_strategy_goal_Operations 
+
  assumes proof_of_sll_strategy3: "sll_strategy3"
  and proof_of_sll_strategy4: "sll_strategy4"
  and proof_of_sll_strategy5: "sll_strategy5"
  and proof_of_sll_strategy6: "sll_strategy6"
  and proof_of_sll_strategy21: "sll_strategy21"
  and proof_of_sll_strategy22: "sll_strategy22"
  and proof_of_sll_strategy14: "sll_strategy14"
  and proof_of_sll_strategy15: "sll_strategy15"
  and proof_of_sll_strategy16: "sll_strategy16"
  and proof_of_sll_strategy17: "sll_strategy17"
  and proof_of_sll_strategy18: "sll_strategy18"
  and proof_of_sll_strategy19: "sll_strategy19"
  and proof_of_sll_strategy20: "sll_strategy20"
  and proof_of_sll_strategy7: "sll_strategy7"
  and proof_of_sll_strategy10: "sll_strategy10"
  and proof_of_sll_strategy11: "sll_strategy11"
  and proof_of_sll_strategy8: "sll_strategy8"
  and proof_of_sll_strategy9: "sll_strategy9"

end
