theory array2_ext_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Array2_ExtLib"
begin

named_theorems array2_ext_strategy_goal_vc_proofs "Primary VC proofs"

locale array2_ext_strategy_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation array2_ext_strategy1 :: "bool" where
  "array2_ext_strategy1 \<equiv>
    (\<forall> sj sm si sn sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((IntArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((IntArray.mixed_missing_i ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = (Array2.mixed_val ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj) :: int))\<rceil>\<^sub>p) &&
        (\<lceil>(Array2.mixed_def ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_int (((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sv))))))))))"

abbreviation array2_ext_strategy2 :: "bool" where
  "array2_ext_strategy2 \<equiv>
    (\<forall> sj sm si sn sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((IntArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((IntArray.mixed_missing_i ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = (Array2.mixed_val ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj) :: int))\<rceil>\<^sub>p) &&
        (\<lceil>(Array2.mixed_def ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_int ((sp + (((si * sm) + sj) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sv))))))))))"

abbreviation array2_ext_strategy3 :: "bool" where
  "array2_ext_strategy3 \<equiv>
    (\<forall> sw sm sn si sj sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sw = sm)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((IntArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((IntArray.mixed_missing_i ((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sw)))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = (Array2.mixed_val ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj) :: int))\<rceil>\<^sub>p) &&
        (\<lceil>(Array2.mixed_def ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_int (((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sw))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sv))))))))))"

abbreviation array2_ext_strategy4 :: "bool" where
  "array2_ext_strategy4 \<equiv>
    (\<forall> sj sm si sn sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((IntArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((IntArray.mixed_missing_i ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_int (((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))))))))))"

abbreviation array2_ext_strategy5 :: "bool" where
  "array2_ext_strategy5 \<equiv>
    (\<forall> sj sm si sn sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((IntArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((IntArray.mixed_missing_i ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_int ((sp + (((si * sm) + sj) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))))))))))"

abbreviation array2_ext_strategy6 :: "bool" where
  "array2_ext_strategy6 \<equiv>
    (\<forall> sw sm sn si sj sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sw = sm)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((IntArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((IntArray.mixed_missing_i ((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sw)))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_int (((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sw))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))))))))))"

abbreviation array2_ext_strategy13 :: "bool" where
  "array2_ext_strategy13 \<equiv>
    (\<forall> sp sm::int. \<forall> srows::(((int option) list) list). \<forall> sn::int.
      ((TT &&
       (emp **
        ((IntArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp)) **
      ((ALL sl::((int list) list).
      (TT &&
        (\<lceil>(srows = (Array2.some_rows (sl) :: (((int option) list) list)))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((IntArray2.full (sp) (sn) (sm) (sl))))))))))"

abbreviation array2_ext_strategy14 :: "bool" where
  "array2_ext_strategy14 \<equiv>
    (\<forall> sp sm::int. \<forall> srows::(((int option) list) list). \<forall> sn::int.
      ((TT &&
       (emp **
        ((IntArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp)) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((IntArray2.undef_full (sp) (sn) (sm)))))))))"

abbreviation array2_ext_strategy15 :: "bool" where
  "array2_ext_strategy15 \<equiv>
    (\<forall> sp sm::int. \<forall> srows::((int list) list). \<forall> sn::int.
      ((TT &&
       (emp **
        ((IntArray2.full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp)) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((IntArray2.undef_full (sp) (sn) (sm)))))))))"

abbreviation array2_ext_strategy19 :: "bool" where
  "array2_ext_strategy19 \<equiv>
    (\<forall> sj sm si sn sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((CharArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.mixed_missing_i ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = (Array2.mixed_val ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj) :: int))\<rceil>\<^sub>p) &&
        (\<lceil>(Array2.mixed_def ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_char (((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sv))))))))))"

abbreviation array2_ext_strategy20 :: "bool" where
  "array2_ext_strategy20 \<equiv>
    (\<forall> sj sm si sn sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((CharArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.mixed_missing_i ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = (Array2.mixed_val ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj) :: int))\<rceil>\<^sub>p) &&
        (\<lceil>(Array2.mixed_def ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_char ((sp + (((si * sm) + sj) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sv))))))))))"

abbreviation array2_ext_strategy21 :: "bool" where
  "array2_ext_strategy21 \<equiv>
    (\<forall> sw sm sn si sj sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sw = sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((CharArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.mixed_missing_i ((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw)))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = (Array2.mixed_val ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj) :: int))\<rceil>\<^sub>p) &&
        (\<lceil>(Array2.mixed_def ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))) (sj))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_char (((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sv))))))))))"

abbreviation array2_ext_strategy22 :: "bool" where
  "array2_ext_strategy22 \<equiv>
    (\<forall> sj sm si sn sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((CharArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.mixed_missing_i ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_char (((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))))))))))"

abbreviation array2_ext_strategy23 :: "bool" where
  "array2_ext_strategy23 \<equiv>
    (\<forall> sj sm si sn sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((CharArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.mixed_missing_i ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_char ((sp + (((si * sm) + sj) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))))))))))"

abbreviation array2_ext_strategy24 :: "bool" where
  "array2_ext_strategy24 \<equiv>
    (\<forall> sw sm sn si sj sp::int. \<forall> srows::(((int option) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sw = sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((CharArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.mixed_missing_i ((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw)))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_char (((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))))))))))"

abbreviation array2_ext_strategy31 :: "bool" where
  "array2_ext_strategy31 \<equiv>
    (\<forall> sp sm::int. \<forall> srows::(((int option) list) list). \<forall> sn::int.
      ((TT &&
       (emp **
        ((CharArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp)) **
      ((ALL sl::((int list) list).
      (TT &&
        (\<lceil>(srows = (Array2.some_rows (sl) :: (((int option) list) list)))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((CharArray2.full (sp) (sn) (sm) (sl))))))))))"

abbreviation array2_ext_strategy32 :: "bool" where
  "array2_ext_strategy32 \<equiv>
    (\<forall> sp sm::int. \<forall> srows::(((int option) list) list). \<forall> sn::int.
      ((TT &&
       (emp **
        ((CharArray2.mixed_full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp)) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((CharArray2.undef_full (sp) (sn) (sm)))))))))"

abbreviation array2_ext_strategy33 :: "bool" where
  "array2_ext_strategy33 \<equiv>
    (\<forall> sp sm::int. \<forall> srows::((int list) list). \<forall> sn::int.
      ((TT &&
       (emp **
        ((CharArray2.full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp)) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((CharArray2.undef_full (sp) (sn) (sm)))))))))"

abbreviation array2_ext_strategy7 :: "bool" where
  "array2_ext_strategy7 \<equiv>
    (\<forall> si sn::int. \<forall> srows::(((int option) list) list). \<forall> sm sp::int. \<forall> srow::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((IntArray.mixed_full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sm) (srow))))) |--
      ((TT && (emp **
        ((IntArray2.mixed_full (sp) (sn) (sm) ((Array2.replace_mixed_row (si) (srow) (srows) :: (((int option) list) list))))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation array2_ext_strategy8 :: "bool" where
  "array2_ext_strategy8 \<equiv>
    (\<forall> sw sm sn si::int. \<forall> srows::(((int option) list) list). \<forall> sp::int. \<forall> srow::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(sw = sm)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((IntArray.mixed_full ((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sw)))) (sm) (srow))))) |--
      ((TT && (emp **
        ((IntArray2.mixed_full (sp) (sn) (sm) ((Array2.replace_mixed_row (si) (srow) (srows) :: (((int option) list) list))))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation array2_ext_strategy9 :: "bool" where
  "array2_ext_strategy9 \<equiv>
    (\<forall> si sn::int. \<forall> srows::(((int option) list) list). \<forall> sm sp::int. \<forall> srow::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((IntArray.mixed_full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sm) (srow))))) |--
      ((TT && (emp **
        ((IntArray2.mixed_full (sp) (sn) (sm) ((Array2.replace_mixed_row (si) (srow) (srows) :: (((int option) list) list))))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation array2_ext_strategy25 :: "bool" where
  "array2_ext_strategy25 \<equiv>
    (\<forall> si sn::int. \<forall> srows::(((int option) list) list). \<forall> sm sp::int. \<forall> srow::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.mixed_full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sm) (srow))))) |--
      ((TT && (emp **
        ((CharArray2.mixed_full (sp) (sn) (sm) ((Array2.replace_mixed_row (si) (srow) (srows) :: (((int option) list) list))))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation array2_ext_strategy26 :: "bool" where
  "array2_ext_strategy26 \<equiv>
    (\<forall> sw sm sn si::int. \<forall> srows::(((int option) list) list). \<forall> sp::int. \<forall> srow::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(sw = sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.mixed_full ((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw)))) (sm) (srow))))) |--
      ((TT && (emp **
        ((CharArray2.mixed_full (sp) (sn) (sm) ((Array2.replace_mixed_row (si) (srow) (srows) :: (((int option) list) list))))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation array2_ext_strategy27 :: "bool" where
  "array2_ext_strategy27 \<equiv>
    (\<forall> si sn::int. \<forall> srows::(((int option) list) list). \<forall> sm sp::int. \<forall> srow::((int option) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.mixed_missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.mixed_full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sm) (srow))))) |--
      ((TT && (emp **
        ((CharArray2.mixed_full (sp) (sn) (sm) ((Array2.replace_mixed_row (si) (srow) (srows) :: (((int option) list) list))))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation array2_ext_strategy10 :: "bool" where
  "array2_ext_strategy10 \<equiv>
    (\<forall> sj sm si sn sp::int.
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.undef_full (sp) (sn) (sm))))) |--
      ((TT && (emp **
        ((IntArray2.undef_missing_i (sp) (si) ((0::int)) (sn) (sm))) **
        ((IntArray.undef_full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sm))))) **
      ((TT && (emp **
        ((poly_undef_store FET_int (((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))))))) -*
      (TT && (emp **
        ((poly_undef_store FET_int (((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))))))))))"

abbreviation array2_ext_strategy11 :: "bool" where
  "array2_ext_strategy11 \<equiv>
    (\<forall> sj sm si sn sp::int.
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.undef_full (sp) (sn) (sm))))) |--
      ((TT && (emp **
        ((IntArray2.undef_missing_i (sp) (si) ((0::int)) (sn) (sm))) **
        ((IntArray.undef_full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sm))))) **
      ((TT && (emp **
        ((poly_undef_store FET_int ((sp + (((si * sm) + sj) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))))))) -*
      (TT && (emp **
        ((poly_undef_store FET_int ((sp + (((si * sm) + sj) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))))))))))"

abbreviation array2_ext_strategy12 :: "bool" where
  "array2_ext_strategy12 \<equiv>
    (\<forall> sw sm sn si sj sp::int.
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sw = sm)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray2.undef_full (sp) (sn) (sm))))) |--
      ((TT && (emp **
        ((IntArray2.undef_missing_i (sp) (si) ((0::int)) (sn) (sm))) **
        ((IntArray.undef_full ((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sw)))) (sm))))) **
      ((TT && (emp **
        ((poly_undef_store FET_int (((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sw))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))))))) -*
      (TT && (emp **
        ((poly_undef_store FET_int (((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sw))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))))))))))"

abbreviation array2_ext_strategy28 :: "bool" where
  "array2_ext_strategy28 \<equiv>
    (\<forall> sj sm si sn sp::int.
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.undef_full (sp) (sn) (sm))))) |--
      ((TT && (emp **
        ((CharArray2.undef_missing_i (sp) (si) ((0::int)) (sn) (sm))) **
        ((CharArray.undef_full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sm))))) **
      ((TT && (emp **
        ((poly_undef_store FET_char (((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))))))) -*
      (TT && (emp **
        ((poly_undef_store FET_char (((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))))))))))"

abbreviation array2_ext_strategy29 :: "bool" where
  "array2_ext_strategy29 \<equiv>
    (\<forall> sj sm si sn sp::int.
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.undef_full (sp) (sn) (sm))))) |--
      ((TT && (emp **
        ((CharArray2.undef_missing_i (sp) (si) ((0::int)) (sn) (sm))) **
        ((CharArray.undef_full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sm))))) **
      ((TT && (emp **
        ((poly_undef_store FET_char ((sp + (((si * sm) + sj) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))))))) -*
      (TT && (emp **
        ((poly_undef_store FET_char ((sp + (((si * sm) + sj) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))))))))))"

abbreviation array2_ext_strategy30 :: "bool" where
  "array2_ext_strategy30 \<equiv>
    (\<forall> sw sm sn si sj sp::int.
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sw = sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.undef_full (sp) (sn) (sm))))) |--
      ((TT && (emp **
        ((CharArray2.undef_missing_i (sp) (si) ((0::int)) (sn) (sm))) **
        ((CharArray.undef_full ((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw)))) (sm))))) **
      ((TT && (emp **
        ((poly_undef_store FET_char (((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))))))) -*
      (TT && (emp **
        ((poly_undef_store FET_char (((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))))))))))"

abbreviation array2_ext_strategy16 :: "bool" where
  "array2_ext_strategy16 \<equiv>
    (\<forall> si sn::int. \<forall> srows::((int list) list). \<forall> sm sp::int. \<forall> srow::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sm) (srow))))) |--
      ((TT && (emp **
        ((CharArray2.full (sp) (sn) (sm) ((Array2.replace_row (si) (srow) (srows) :: ((int list) list))))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation array2_ext_strategy17 :: "bool" where
  "array2_ext_strategy17 \<equiv>
    (\<forall> sw sm sn si::int. \<forall> srows::((int list) list). \<forall> sp::int. \<forall> srow::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(sw = sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.full ((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw)))) (sm) (srow))))) |--
      ((TT && (emp **
        ((CharArray2.full (sp) (sn) (sm) ((Array2.replace_row (si) (srow) (srows) :: ((int list) list))))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation array2_ext_strategy18 :: "bool" where
  "array2_ext_strategy18 \<equiv>
    (\<forall> si sn::int. \<forall> srows::((int list) list). \<forall> sm sp::int. \<forall> srow::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sm) (srow))))) |--
      ((TT && (emp **
        ((CharArray2.full (sp) (sn) (sm) ((Array2.replace_row (si) (srow) (srows) :: ((int list) list))))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Array2.replace_row", "CharArray.full", "CharArray2.missing_i", "CharArray.undef_full", "CharArray2.undef_missing_i", "IntArray.undef_full", "IntArray2.undef_missing_i", "CharArray.mixed_full", "Array2.replace_mixed_row", "IntArray.mixed_full", "CharArray2.undef_full", "CharArray2.full", "CharArray.mixed_missing_i", "CharArray2.mixed_missing_i", "CharArray2.mixed_full", "IntArray2.undef_full", "IntArray2.full", "Array2.some_rows", "Array2.mixed_def", "Array2.mixed_val", "IntArray.mixed_missing_i", "IntArray2.mixed_missing_i", "IntArray2.mixed_full"]\<close>

end

locale array2_ext_Strategy_Correct = QCP32BE_Rules  + array2_ext_strategy_goal_Operations 
+
  assumes proof_of_array2_ext_strategy1: "array2_ext_strategy1"
  and proof_of_array2_ext_strategy2: "array2_ext_strategy2"
  and proof_of_array2_ext_strategy3: "array2_ext_strategy3"
  and proof_of_array2_ext_strategy4: "array2_ext_strategy4"
  and proof_of_array2_ext_strategy5: "array2_ext_strategy5"
  and proof_of_array2_ext_strategy6: "array2_ext_strategy6"
  and proof_of_array2_ext_strategy13: "array2_ext_strategy13"
  and proof_of_array2_ext_strategy14: "array2_ext_strategy14"
  and proof_of_array2_ext_strategy15: "array2_ext_strategy15"
  and proof_of_array2_ext_strategy19: "array2_ext_strategy19"
  and proof_of_array2_ext_strategy20: "array2_ext_strategy20"
  and proof_of_array2_ext_strategy21: "array2_ext_strategy21"
  and proof_of_array2_ext_strategy22: "array2_ext_strategy22"
  and proof_of_array2_ext_strategy23: "array2_ext_strategy23"
  and proof_of_array2_ext_strategy24: "array2_ext_strategy24"
  and proof_of_array2_ext_strategy31: "array2_ext_strategy31"
  and proof_of_array2_ext_strategy32: "array2_ext_strategy32"
  and proof_of_array2_ext_strategy33: "array2_ext_strategy33"
  and proof_of_array2_ext_strategy7: "array2_ext_strategy7"
  and proof_of_array2_ext_strategy8: "array2_ext_strategy8"
  and proof_of_array2_ext_strategy9: "array2_ext_strategy9"
  and proof_of_array2_ext_strategy25: "array2_ext_strategy25"
  and proof_of_array2_ext_strategy26: "array2_ext_strategy26"
  and proof_of_array2_ext_strategy27: "array2_ext_strategy27"
  and proof_of_array2_ext_strategy10: "array2_ext_strategy10"
  and proof_of_array2_ext_strategy11: "array2_ext_strategy11"
  and proof_of_array2_ext_strategy12: "array2_ext_strategy12"
  and proof_of_array2_ext_strategy28: "array2_ext_strategy28"
  and proof_of_array2_ext_strategy29: "array2_ext_strategy29"
  and proof_of_array2_ext_strategy30: "array2_ext_strategy30"
  and proof_of_array2_ext_strategy16: "array2_ext_strategy16"
  and proof_of_array2_ext_strategy17: "array2_ext_strategy17"
  and proof_of_array2_ext_strategy18: "array2_ext_strategy18"

end
