theory array3_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems array3_strategy_goal_vc_proofs "Primary VC proofs"

locale array3_strategy_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation array3_strategy1 :: "bool" where
  "array3_strategy1 \<equiv>
    (\<forall> sak sk si sn sm sam sp::int. \<forall> scubes::(((int list) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int list) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(sam = sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sak = sk)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray3.full (sp) (sn) (sm) (sk) (scubes))))) |--
      ((TT && (emp **
        ((IntArray3.missing_i (sp) (si) ((0::int)) (sn) (sm) (sk) (scubes))))) **
      ((ALL splane::((int list) list).
      (TT &&
        (\<lceil>(splane = (Znth (si) (scubes) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z)))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((IntArray2.full ((sp + (si * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sak) * sam)))) (sm) (sk) (splane))))))))))"

abbreviation array3_strategy2 :: "bool" where
  "array3_strategy2 \<equiv>
    (\<forall> sak2 sk sam sm sn si sj sl sak sp::int. \<forall> scubes::(((int list) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int list) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sj)\<rceil>\<^sub>p) &&
        (\<lceil>(sj < sm)\<rceil>\<^sub>p) &&
        (\<lceil>(0 <= sl)\<rceil>\<^sub>p) &&
        (\<lceil>(sl < sk)\<rceil>\<^sub>p) &&
        (\<lceil>(sam = sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sak = sk)\<rceil>\<^sub>p) &&
        (\<lceil>(sak2 = sk)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray3.full (sp) (sn) (sm) (sk) (scubes))))) |--
      ((TT && (emp **
        ((IntArray3.missing_i (sp) (si) ((0::int)) (sn) (sm) (sk) (scubes))) **
        ((IntArray2.full ((sp + (si * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sak) * sam)))) (sm) (sk) ((Znth (si) (scubes) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) **
      ((ALL sv::int.
      (TT && (emp **
        ((poly_store FET_int ((((sp + (si * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sak) * sam))) + (sj * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sak2))) + (sl * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sv))))) -*
      (TT && (emp **
        ((poly_store FET_int ((((sp + (si * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sak) * sam))) + (sj * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sak2))) + (sl * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) (sv))))))))))"

abbreviation array3_strategy6 :: "bool" where
  "array3_strategy6 \<equiv>
    (\<forall> sak2 sk sam sm sn si sak sp::int. \<forall> scubes::(((int list) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int list) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(sam = sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sak = sk)\<rceil>\<^sub>p) &&
        (\<lceil>(sak2 = sk)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray3.full (sp) (sn) (sm) (sk) (scubes))))) |--
      ((TT && (emp **
        ((IntArray3.missing_i (sp) (si) ((0::int)) (sn) (sm) (sk) (scubes))))) **
      ((ALL splane::((int list) list).
      (TT &&
        (\<lceil>(splane = (Znth (si) (scubes) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z)))\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((IntArray2.full (((sp + (si * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sak) * sam))) + ((0::int) * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sak2)))) (sm) (sk) (splane))))))))))"

abbreviation array3_strategy4 :: "bool" where
  "array3_strategy4 \<equiv>
    (\<forall> sp sm::int. \<forall> scubes1::(((int list) list) list). \<forall> sk sn::int.
      ((TT &&
       (emp **
        ((IntArray3.full (sp) (sn) (sm) (sk) (scubes1))))) |--
      ((TT && (emp)) **
      ((ALL scubes2::(((int list) list) list).
      (TT &&
        (\<lceil>(scubes1 = scubes2)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((IntArray3.full (sp) (sn) (sm) (sk) (scubes2))))))))))"

abbreviation array3_strategy5 :: "bool" where
  "array3_strategy5 \<equiv>
    (\<forall> sp slo sm::int. \<forall> scubes::(((int list) list) list). \<forall> sk shi si::int.
      ((TT &&
       (emp **
        ((IntArray3.missing_i (sp) (si) (slo) (shi) (sm) (sk) (scubes))))) |--
      ((TT && (emp)) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((IntArray3.missing_i (sp) (si) (slo) (shi) (sm) (sk) (scubes)))))))))"

abbreviation array3_strategy3 :: "bool" where
  "array3_strategy3 \<equiv>
    (\<forall> sak sk si sn sm sam sp::int. \<forall> scubes::(((int list) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int list) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(sam = sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sak = sk)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray3.missing_i (sp) (si) ((0::int)) (sn) (sm) (sk) (scubes))) **
        ((IntArray2.full ((sp + (si * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sak) * sam)))) (sm) (sk) ((Znth (si) (scubes) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) |--
      ((TT && (emp **
        ((IntArray3.full (sp) (sn) (sm) (sk) (scubes))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation array3_strategy7 :: "bool" where
  "array3_strategy7 \<equiv>
    (\<forall> sak2 sk sam sm sn si sak sp::int. \<forall> scubes::(((int list) list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z::((int list) list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
        (\<lceil>(sam = sm)\<rceil>\<^sub>p) &&
        (\<lceil>(sak = sk)\<rceil>\<^sub>p) &&
        (\<lceil>(sak2 = sk)\<rceil>\<^sub>p) &&
       (emp **
        ((IntArray3.missing_i (sp) (si) ((0::int)) (sn) (sm) (sk) (scubes))) **
        ((IntArray2.full (((sp + (si * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sak) * sam))) + ((0::int) * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * sak2)))) (sm) (sk) ((Znth (si) (scubes) (s_x5f__x5f_default_x5f_app1_x5f_app1_x5f_Z))))))) |--
      ((TT && (emp **
        ((IntArray3.full (sp) (sn) (sm) (sk) (scubes))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray2.full", "IntArray3.missing_i", "IntArray3.full"]\<close>

end

locale array3_Strategy_Correct = QCP32BE_Rules  + array3_strategy_goal_Operations 
+
  assumes proof_of_array3_strategy1: "array3_strategy1"
  and proof_of_array3_strategy2: "array3_strategy2"
  and proof_of_array3_strategy6: "array3_strategy6"
  and proof_of_array3_strategy4: "array3_strategy4"
  and proof_of_array3_strategy5: "array3_strategy5"
  and proof_of_array3_strategy3: "array3_strategy3"
  and proof_of_array3_strategy7: "array3_strategy7"

end
