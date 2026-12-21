theory array2_char_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems array2_char_strategy_goal_vc_proofs "Primary VC proofs"

locale array2_char_strategy_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation array2_char_strategy1 :: "bool" where
  "array2_char_strategy1 \<equiv>
    (\<forall> sj sm si sn sp::int. \<forall> srows::((int list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_Z::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((CharArray2.missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.missing_i ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = (Znth (sj) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))) ((0::int)) :: int))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_char (((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sv))))))))))"

abbreviation array2_char_strategy6 :: "bool" where
  "array2_char_strategy6 \<equiv>
    (\<forall> sj sm si sn sp::int. \<forall> srows::((int list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_Z::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((CharArray2.missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.missing_i ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = (Znth (sj) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))) ((0::int)) :: int))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_char ((sp + (((si * sm) + sj) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sv))))))))))"

abbreviation array2_char_strategy7 :: "bool" where
  "array2_char_strategy7 \<equiv>
    (\<forall> sw sm sn si sj sp::int. \<forall> srows::((int list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_Z::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sw = sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.full (sp) (sn) (sm) (srows))))) |--
      ((TT && (emp **
        ((CharArray2.missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.missing_i ((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw)))) (sj) ((0::int)) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = (Znth (sj) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))) ((0::int)) :: int))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_char (((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw))) + (sj * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sv))))))))))"

abbreviation array2_char_strategy4 :: "bool" where
  "array2_char_strategy4 \<equiv>
    (\<forall> sp sm::int. \<forall> srows1::((int list) list). \<forall> sn::int.
      ((TT &&
       (emp **
        ((CharArray2.full (sp) (sn) (sm) (srows1))))) |--
      ((TT && (emp)) **
      ((ALL srows2::((int list) list).
      (TT &&
        (\<lceil>(srows1 = srows2)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((CharArray2.full (sp) (sn) (sm) (srows2))))))))))"

abbreviation array2_char_strategy5 :: "bool" where
  "array2_char_strategy5 \<equiv>
    (\<forall> sp slo sm::int. \<forall> srows::((int list) list). \<forall> shi si::int.
      ((TT &&
       (emp **
        ((CharArray2.missing_i (sp) (si) (slo) (shi) (sm) (srows))))) |--
      ((TT && (emp)) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((CharArray2.missing_i (sp) (si) (slo) (shi) (sm) (srows)))))))))"

abbreviation array2_char_strategy2 :: "bool" where
  "array2_char_strategy2 \<equiv>
    (\<forall> si sn sm sp::int. \<forall> srows::((int list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_Z::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))))))) |--
      ((TT && (emp **
        ((CharArray2.full (sp) (sn) (sm) (srows))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation array2_char_strategy8 :: "bool" where
  "array2_char_strategy8 \<equiv>
    (\<forall> sw sm sn si sp::int. \<forall> srows::((int list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_Z::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(sw = sm)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.full ((sp + (si * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * sw)))) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))))))) |--
      ((TT && (emp **
        ((CharArray2.full (sp) (sn) (sm) (srows))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation array2_char_strategy9 :: "bool" where
  "array2_char_strategy9 \<equiv>
    (\<forall> si sn sm sp::int. \<forall> srows::((int list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_Z::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
       (emp **
        ((CharArray2.missing_i (sp) (si) ((0::int)) (sn) (sm) (srows))) **
        ((CharArray.full ((sp + ((si * sm) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) (sm) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))))))) |--
      ((TT && (emp **
        ((CharArray2.full (sp) (sn) (sm) (srows))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.full", "Znth", "CharArray.missing_i", "CharArray2.missing_i", "CharArray2.full"]\<close>

end

locale array2_char_Strategy_Correct = QCP32BE_Rules  + array2_char_strategy_goal_Operations 
+
  assumes proof_of_array2_char_strategy1: "array2_char_strategy1"
  and proof_of_array2_char_strategy6: "array2_char_strategy6"
  and proof_of_array2_char_strategy7: "array2_char_strategy7"
  and proof_of_array2_char_strategy4: "array2_char_strategy4"
  and proof_of_array2_char_strategy5: "array2_char_strategy5"
  and proof_of_array2_char_strategy2: "array2_char_strategy2"
  and proof_of_array2_char_strategy8: "array2_char_strategy8"
  and proof_of_array2_char_strategy9: "array2_char_strategy9"

end
