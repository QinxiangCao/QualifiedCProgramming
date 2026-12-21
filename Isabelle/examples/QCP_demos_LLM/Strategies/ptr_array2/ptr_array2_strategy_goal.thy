theory ptr_array2_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems ptr_array2_strategy_goal_vc_proofs "Primary VC proofs"

locale ptr_array2_strategy_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation ptr_array2_strategy1 :: "bool" where
  "ptr_array2_strategy1 \<equiv>
    (\<forall> si sn sp::int. \<forall> srows::((int list) list). \<forall> s_x5f__x5f_default_x5f_app1_x5f_Z::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
       (emp **
        ((CharPtrArray2.full (sp) (sn) (srows))))) |--
      ((EX srow_x5f_ptr::int.
      (TT && (emp **
        ((CharPtrArray2.missing_i (sp) (sn) (si) (srow_x5f_ptr) (srows))) **
        ((CharArray.full (srow_x5f_ptr) ((Zlength ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))) :: int)) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = srow_x5f_ptr)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_ptr ((sp + (si * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr))))) (sv)))))))))))"

abbreviation ptr_array2_strategy4 :: "bool" where
  "ptr_array2_strategy4 \<equiv>
    (\<forall> sp::int. \<forall> srows1::((int list) list). \<forall> sn::int.
      ((TT &&
       (emp **
        ((CharPtrArray2.full (sp) (sn) (srows1))))) |--
      ((TT && (emp)) **
      ((ALL srows2::((int list) list).
      (TT &&
        (\<lceil>(srows1 = srows2)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((CharPtrArray2.full (sp) (sn) (srows2))))))))))"

abbreviation ptr_array2_strategy5 :: "bool" where
  "ptr_array2_strategy5 \<equiv>
    (\<forall> sp si::int. \<forall> srows::((int list) list). \<forall> srow_x5f_ptr sn::int.
      ((TT &&
       (emp **
        ((CharPtrArray2.missing_i (sp) (sn) (si) (srow_x5f_ptr) (srows))))) |--
      ((TT && (emp)) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((CharPtrArray2.missing_i (sp) (sn) (si) (srow_x5f_ptr) (srows)))))))))"

abbreviation ptr_array2_strategy2 :: "bool" where
  "ptr_array2_strategy2 \<equiv>
    (\<forall> si sn::int. \<forall> srows::((int list) list). \<forall> srow_x5f_ptr sp::int. \<forall> s_x5f__x5f_default_x5f_app1_x5f_Z::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
       (emp **
        ((CharPtrArray2.missing_i (sp) (sn) (si) (srow_x5f_ptr) (srows))) **
        ((CharArray.full (srow_x5f_ptr) ((Zlength ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))) :: int)) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))))) **
        ((poly_store FET_ptr ((sp + (si * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr))))) (srow_x5f_ptr))))) |--
      ((TT && (emp **
        ((CharPtrArray2.full (sp) (sn) (srows))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Zlength", "CharArray.full", "CharPtrArray2.missing_i", "CharPtrArray2.full"]\<close>

end

locale ptr_array2_Strategy_Correct = QCP32BE_Rules  + ptr_array2_strategy_goal_Operations 
+
  assumes proof_of_ptr_array2_strategy1: "ptr_array2_strategy1"
  and proof_of_ptr_array2_strategy4: "ptr_array2_strategy4"
  and proof_of_ptr_array2_strategy5: "ptr_array2_strategy5"
  and proof_of_ptr_array2_strategy2: "ptr_array2_strategy2"

end
