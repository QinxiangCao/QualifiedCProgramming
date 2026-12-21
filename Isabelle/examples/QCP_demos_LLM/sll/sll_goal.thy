theory sll_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_sll.sll_lib" "Strategy_sll.sll_strategy_goal" "sll_c_program"
begin

named_theorems sll_goal_vc_proofs "Primary VC proofs"

locale sll_goal_Operations = QCP32BE_Operations  + CEnv sll_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> sll_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredlist", "(sll_def_h_program.StructPredlist sll_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(sll_def_h_program.UndefStructPredlist sll_c_program.ProgramCEnv)"), ("StructPaddinglist", "sll_def_h_program.StructPaddinglist"), ("zero_record_list", "sll_def_h_program.zero_record_list"), ("make_record_list", "sll_def_h_program.make_record_list"), ("list_data", "sll_def_h_program.list_data"), ("list_next", "sll_def_h_program.list_next")]\<close>

abbreviation length_safety_wit_1 :: "bool" where
  "length_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (p::int).
      (((Zlength l) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (sll p l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation length_safety_wit_2 :: "bool" where
  "length_safety_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (pnext::int) (pdata::int) (n::int) (p_2::int).
      ((l = (l1 @ l2)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 ~= 0) \<longrightarrow>
      (l2 = (pdata # l3)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> pdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> pnext)
  ** (sllseg p p_2 l1)
  ** (sll pnext l3)) |-- (  \<lceil>((n + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n + 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (pnext::int) (pdata::int) (n::int) (p_2::int).
      ((l = (l1 @ l2)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 ~= 0) \<longrightarrow>
      (l2 = (pdata # l3)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> pdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> pnext)
  ** (sllseg p p_2 l1)
  ** (sll pnext l3)) |-- (  \<lceil>((n + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n + 1))\<rceil>\<^sub>p)))))"

abbreviation length_safety_wit_2_split_goal_1 :: "bool" where
  "length_safety_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (pnext::int) (pdata::int) (n::int) (p_2::int).
      ((l = (l1 @ l2)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 ~= 0) \<longrightarrow>
      (l2 = (pdata # l3)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> pdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> pnext)
  ** (sllseg p p_2 l1)
  ** (sll pnext l3)) |-- (  \<lceil>((n + 1) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation length_safety_wit_2_split_goal_2 :: "bool" where
  "length_safety_wit_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (pnext::int) (pdata::int) (n::int) (p_2::int).
      ((l = (l1 @ l2)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 ~= 0) \<longrightarrow>
      (l2 = (pdata # l3)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> pdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> pnext)
  ** (sllseg p p_2 l1)
  ** (sll pnext l3)) |-- (  \<lceil>((INT_MIN) <= (n + 1))\<rceil>\<^sub>p))))"

abbreviation length_safety_wit_3 :: "bool" where
  "length_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (pnext::int) (pdata::int) (n::int) (p_2::int).
      ((l = (l1 @ l2)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 ~= 0) \<longrightarrow>
      (l2 = (pdata # l3)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> pdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> pnext)
  ** (sllseg p p_2 l1)
  ** (sll pnext l3)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation length_entail_wit_1 :: "bool" where
  "length_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (p::int).
      (((Zlength l) <= INT_MAX) \<longrightarrow>
      ((  (sll p l)) |-- (  EX l1::(int list). EX l2::(int list).
  \<lceil>(l = (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 = (Zlength l1))\<rceil>\<^sub>p
  &&  (sllseg p p l1)
  ** (sll p l2)))))) \<or>
(
(\<forall> (l::(int list)).
      (((Zlength l) <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Zlength ([] :: int list)))\<rceil>\<^sub>p &&
  \<lceil>(l = (([] :: int list) @ l))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation length_entail_wit_1_split_goal_1 :: "bool" where
  "length_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)).
      (((Zlength l) <= INT_MAX) \<longrightarrow>
      (0 = (Zlength ([] :: int list)))))"

abbreviation length_entail_wit_1_split_goal_2 :: "bool" where
  "length_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (l::(int list)).
      (((Zlength l) <= INT_MAX) \<longrightarrow>
      (l = (([] :: int list) @ l))))"

abbreviation length_entail_wit_2 :: "bool" where
  "length_entail_wit_2 \<equiv>
    (\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (n::int) (p_2::int).
      ((l = (l1 @ l2)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 ~= 0) \<longrightarrow>
      ((  (sllseg p p_2 l1)
  ** (sll p_2 l2)) |-- (  EX l1_2::(int list). EX l2_2::(int list). EX l3::(int list). EX pnext::int. EX pdata::int.
  \<lceil>(l = (l1_2 @ l2_2))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>(p_2 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l2_2 = (pdata # l3))\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) <= INT_MAX)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> pdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> pnext)
  ** (sllseg p p_2 l1_2)
  ** (sll pnext l3)))))"

abbreviation length_entail_wit_3 :: "bool" where
  "length_entail_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (pnext::int) (pdata::int) (n::int) (p_2::int).
      ((l = (l1 @ l2)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 ~= 0) \<longrightarrow>
      (l2 = (pdata # l3)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> pdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> pnext)
  ** (sllseg p p_2 l1)
  ** (sll pnext l3)) |-- (  EX l1_2::(int list). EX l2_2::(int list).
  \<lceil>(l = (l1_2 @ l2_2))\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((n + 1) = (Zlength l1_2))\<rceil>\<^sub>p
  &&  (sllseg p pnext l1_2)
  ** (sll pnext l2_2)))))) \<or>
(
(\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (pnext::int) (pdata::int) (n::int) (p_2::int).
      ((pdata <= INT_MAX) \<longrightarrow>
      (pdata >= INT_MIN) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 ~= 0) \<longrightarrow>
      (l2 = (pdata # l3)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> pdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> pnext)
  ** (sllseg p p_2 l1)) |-- (  EX l1_2::(int list).
  \<lceil>(l = (l1_2 @ l3))\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((n + 1) = (Zlength l1_2))\<rceil>\<^sub>p
  &&  (sllseg p pnext l1_2))))))"

abbreviation length_return_wit_1 :: "bool" where
  "length_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (n::int) (p_2::int).
      ((l = (l1 @ l2)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 = 0) \<longrightarrow>
      ((  (sllseg p p_2 l1)
  ** (sll p_2 l2)) |-- (  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p
  &&  (sll p l)))))) \<or>
(
(\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (n::int) (p_2::int).
      ((l = (l1 @ l2)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 = 0) \<longrightarrow>
      ((  (sllseg p p_2 l1)
  ** (sll p_2 l2)) |-- (  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p
  &&  (sll p l))))))"

abbreviation length_return_wit_1_split_goal_1 :: "bool" where
  "length_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (n::int) (p_2::int).
      ((l = (l1 @ l2)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 = 0) \<longrightarrow>
      ((  (sllseg p p_2 l1)
  ** (sll p_2 l2)) |-- (  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p))))"

abbreviation length_return_wit_1_split_goal_spatial :: "bool" where
  "length_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (p::int) (l1::(int list)) (l2::(int list)) (n::int) (p_2::int).
      ((l = (l1 @ l2)) \<longrightarrow>
      ((Zlength l) <= INT_MAX) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (p_2 = 0) \<longrightarrow>
      ((  (sllseg p p_2 l1)
  ** (sll p_2 l2)) |-- (  (sll p l)))))"

abbreviation reverse_safety_wit_1 :: "bool" where
  "reverse_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (p::int).
      ((  ((cenv_variable_address qcp_selected_env ''w'') # PTR |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (sll p l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p)))"

abbreviation reverse_entail_wit_1 :: "bool" where
  "reverse_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (p::int).
      ((  (sll p l)) |-- (  EX l1::(int list). EX l2::(int list).
  \<lceil>(l = ((rev l1 :: (int list)) @ l2))\<rceil>\<^sub>p
  &&  (sll (0::int) l1)
  ** (sll p l2))))) \<or>
(
(\<forall> (l::(int list)).
      ((  TT && emp ) |-- (  \<lceil>(l = ((rev ([] :: int list) :: (int list)) @ l))\<rceil>\<^sub>p
  &&  emp))))"

abbreviation reverse_entail_wit_1_split_goal_1 :: "bool" where
  "reverse_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)).
      (l = ((rev ([] :: int list) :: (int list)) @ l)))"

abbreviation reverse_entail_wit_2 :: "bool" where
  "reverse_entail_wit_2 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (w::int) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      ((  (sll w l1)
  ** (sll v l2)) |-- (  EX l1_2::(int list). EX l2_2::(int list). EX l2_new::(int list). EX vnext::int. EX vdata::int.
  \<lceil>(l = ((rev l1_2 :: (int list)) @ l2_2))\<rceil>\<^sub>p &&
  \<lceil>(v ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l2_2 = (vdata # l2_new))\<rceil>\<^sub>p
  &&  (sll w l1_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''data'') # INT |-> vdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> vnext)
  ** (sll vnext l2_new)))))"

abbreviation reverse_entail_wit_3 :: "bool" where
  "reverse_entail_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (l2_new::(int list)) (vnext::int) (vdata::int) (v::int) (w::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (vdata # l2_new)) \<longrightarrow>
      ((  (sll w l1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''data'') # INT |-> vdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> w)
  ** (sll vnext l2_new)) |-- (  EX l1_2::(int list). EX l2_2::(int list).
  \<lceil>(l = ((rev l1_2 :: (int list)) @ l2_2))\<rceil>\<^sub>p
  &&  (sll v l1_2)
  ** (sll vnext l2_2)))))) \<or>
(
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (l2_new::(int list)) (vdata::int) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (vdata # l2_new)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(l = ((rev (vdata # l1) :: (int list)) @ l2_new))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_entail_wit_3_split_goal_1 :: "bool" where
  "reverse_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (l2_new::(int list)) (vdata::int) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (vdata # l2_new)) \<longrightarrow>
      (l = ((rev (vdata # l1) :: (int list)) @ l2_new))))"

abbreviation reverse_return_wit_1 :: "bool" where
  "reverse_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (w::int) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll w l1)
  ** (sll v l2)) |-- (  (sll w (rev l :: (int list)))))))) \<or>
(
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll v l2)) |-- (  \<lceil>(l1 = (rev l :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_return_wit_1_split_goal_1 :: "bool" where
  "reverse_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll v l2)) |-- (  \<lceil>(l1 = (rev l :: (int list)))\<rceil>\<^sub>p))))"

abbreviation reverse_return_wit_1_split_goal_spatial :: "bool" where
  "reverse_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll v l2)) |-- (  TT && emp ))))"

abbreviation reverse_alter_style1_safety_wit_1 :: "bool" where
  "reverse_alter_style1_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (p::int).
      ((  ((cenv_variable_address qcp_selected_env ''w'') # PTR |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (sll p l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p)))"

abbreviation reverse_alter_style1_entail_wit_1 :: "bool" where
  "reverse_alter_style1_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (p::int).
      ((  (sll p l)) |-- (  EX l1::(int list). EX l2::(int list).
  \<lceil>(l = ((rev l1 :: (int list)) @ l2))\<rceil>\<^sub>p
  &&  (sll (0::int) l1)
  ** (sll p l2))))) \<or>
(
(\<forall> (l::(int list)).
      ((  TT && emp ) |-- (  \<lceil>(l = ((rev ([] :: int list) :: (int list)) @ l))\<rceil>\<^sub>p
  &&  emp))))"

abbreviation reverse_alter_style1_entail_wit_1_split_goal_1 :: "bool" where
  "reverse_alter_style1_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)).
      (l = ((rev ([] :: int list) :: (int list)) @ l)))"

abbreviation reverse_alter_style1_entail_wit_2 :: "bool" where
  "reverse_alter_style1_entail_wit_2 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (w::int) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      ((  (sll w l1)
  ** (sll v l2)) |-- (  EX l1_2::(int list). EX l2_2::(int list). EX x::int. EX xs::(int list). EX vn::int.
  \<lceil>(l = ((rev l1_2 :: (int list)) @ l2_2))\<rceil>\<^sub>p &&
  \<lceil>(v ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l2_2 = (x # xs))\<rceil>\<^sub>p
  &&  (sll w l1_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> vn)
  ** (sll vn xs)))))"

abbreviation reverse_alter_style1_entail_wit_3 :: "bool" where
  "reverse_alter_style1_entail_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (x::int) (xs::(int list)) (vn::int) (v::int) (w::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (x # xs)) \<longrightarrow>
      ((  (sll w l1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> w)
  ** (sll vn xs)) |-- (  EX l1_2::(int list). EX l2_2::(int list).
  \<lceil>(l = ((rev l1_2 :: (int list)) @ l2_2))\<rceil>\<^sub>p
  &&  (sll v l1_2)
  ** (sll vn l2_2)))))) \<or>
(
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (x::int) (xs::(int list)) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (x # xs)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(l = ((rev (x # l1) :: (int list)) @ xs))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_alter_style1_entail_wit_3_split_goal_1 :: "bool" where
  "reverse_alter_style1_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (x::int) (xs::(int list)) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (x # xs)) \<longrightarrow>
      (l = ((rev (x # l1) :: (int list)) @ xs))))"

abbreviation reverse_alter_style1_return_wit_1 :: "bool" where
  "reverse_alter_style1_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (w::int) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll w l1)
  ** (sll v l2)) |-- (  (sll w (rev l :: (int list)))))))) \<or>
(
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll v l2)) |-- (  \<lceil>(l1 = (rev l :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_alter_style1_return_wit_1_split_goal_1 :: "bool" where
  "reverse_alter_style1_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll v l2)) |-- (  \<lceil>(l1 = (rev l :: (int list)))\<rceil>\<^sub>p))))"

abbreviation reverse_alter_style1_return_wit_1_split_goal_spatial :: "bool" where
  "reverse_alter_style1_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll v l2)) |-- (  TT && emp ))))"

abbreviation reverse_alter_style2_safety_wit_1 :: "bool" where
  "reverse_alter_style2_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (p::int).
      ((  ((cenv_variable_address qcp_selected_env ''w'') # PTR |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (sll p l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p)))"

abbreviation reverse_alter_style2_entail_wit_1 :: "bool" where
  "reverse_alter_style2_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (p::int).
      ((  (sll p l)) |-- (  EX l1::(int list). EX l2::(int list).
  \<lceil>(l = ((rev l1 :: (int list)) @ l2))\<rceil>\<^sub>p
  &&  (sll (0::int) l1)
  ** (sll p l2))))) \<or>
(
(\<forall> (l::(int list)).
      ((  TT && emp ) |-- (  \<lceil>(l = ((rev ([] :: int list) :: (int list)) @ l))\<rceil>\<^sub>p
  &&  emp))))"

abbreviation reverse_alter_style2_entail_wit_1_split_goal_1 :: "bool" where
  "reverse_alter_style2_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)).
      (l = ((rev ([] :: int list) :: (int list)) @ l)))"

abbreviation reverse_alter_style2_entail_wit_2 :: "bool" where
  "reverse_alter_style2_entail_wit_2 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (w_inv::int) (v_inv::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v_inv ~= 0) \<longrightarrow>
      ((  (sll w_inv l1)
  ** (sll v_inv l2)) |-- (  EX l1_2::(int list). EX l2_2::(int list). EX x::int. EX xs::(int list). EX v_inv_next::int.
  \<lceil>(l = ((rev l1_2 :: (int list)) @ l2_2))\<rceil>\<^sub>p &&
  \<lceil>(v_inv ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l2_2 = (x # xs))\<rceil>\<^sub>p
  &&  (sll w_inv l1_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v_inv) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v_inv) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v_inv_next)
  ** (sll v_inv_next xs)))))"

abbreviation reverse_alter_style2_entail_wit_3 :: "bool" where
  "reverse_alter_style2_entail_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (w_inv::int) (v_inv::int) (x::int) (xs::(int list)) (v_inv_next::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v_inv ~= 0) \<longrightarrow>
      (l2 = (x # xs)) \<longrightarrow>
      ((  (sll w_inv l1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v_inv) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v_inv) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> w_inv)
  ** (sll v_inv_next xs)) |-- (  EX l1_2::(int list). EX l2_2::(int list).
  \<lceil>(l = ((rev l1_2 :: (int list)) @ l2_2))\<rceil>\<^sub>p
  &&  (sll v_inv l1_2)
  ** (sll v_inv_next l2_2)))))) \<or>
(
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v_inv::int) (x::int) (xs::(int list)).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v_inv ~= 0) \<longrightarrow>
      (l2 = (x # xs)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(l = ((rev (x # l1) :: (int list)) @ xs))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_alter_style2_entail_wit_3_split_goal_1 :: "bool" where
  "reverse_alter_style2_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v_inv::int) (x::int) (xs::(int list)).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v_inv ~= 0) \<longrightarrow>
      (l2 = (x # xs)) \<longrightarrow>
      (l = ((rev (x # l1) :: (int list)) @ xs))))"

abbreviation reverse_alter_style2_return_wit_1 :: "bool" where
  "reverse_alter_style2_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (w_inv::int) (v_inv::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v_inv = 0) \<longrightarrow>
      ((  (sll w_inv l1)
  ** (sll v_inv l2)) |-- (  (sll w_inv (rev l :: (int list)))))))) \<or>
(
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v_inv::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v_inv = 0) \<longrightarrow>
      ((  (sll v_inv l2)) |-- (  \<lceil>(l1 = (rev l :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_alter_style2_return_wit_1_split_goal_1 :: "bool" where
  "reverse_alter_style2_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v_inv::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v_inv = 0) \<longrightarrow>
      ((  (sll v_inv l2)) |-- (  \<lceil>(l1 = (rev l :: (int list)))\<rceil>\<^sub>p))))"

abbreviation reverse_alter_style2_return_wit_1_split_goal_spatial :: "bool" where
  "reverse_alter_style2_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v_inv::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v_inv = 0) \<longrightarrow>
      ((  (sll v_inv l2)) |-- (  TT && emp ))))"

abbreviation reverse_alter_style3_safety_wit_1 :: "bool" where
  "reverse_alter_style3_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (p::int).
      ((  ((cenv_variable_address qcp_selected_env ''v'') # PTR |->_)
  ** ((cenv_variable_address qcp_selected_env ''w'') # PTR |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (sll p l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p)))"

abbreviation reverse_alter_style3_entail_wit_1 :: "bool" where
  "reverse_alter_style3_entail_wit_1 \<equiv>
    (\<forall> (l::(int list)) (p::int).
      ((  (sll p l)) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>(p = p)\<rceil>\<^sub>p
  &&  (sll (0::int) ([] :: int list))
  ** (sll p l))))"

abbreviation reverse_alter_style3_entail_wit_2 :: "bool" where
  "reverse_alter_style3_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (p::int) (w::int) (v::int).
      ((w = 0) \<longrightarrow>
      (v = p) \<longrightarrow>
      ((  (sll w ([] :: int list))
  ** (sll v l)) |-- (  EX l1::(int list). EX l2::(int list).
  \<lceil>(l = ((rev l1 :: (int list)) @ l2))\<rceil>\<^sub>p
  &&  (sll w l1)
  ** (sll v l2)))))) \<or>
(
(\<forall> (l::(int list)) (p::int) (w::int) (v::int).
      ((w = 0) \<longrightarrow>
      (w = 0) \<longrightarrow>
      (v = p) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(l = ((rev ([] :: int list) :: (int list)) @ l))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_alter_style3_entail_wit_2_split_goal_1 :: "bool" where
  "reverse_alter_style3_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (p::int) (w::int) (v::int).
      ((w = 0) \<longrightarrow>
      (w = 0) \<longrightarrow>
      (v = p) \<longrightarrow>
      (l = ((rev ([] :: int list) :: (int list)) @ l))))"

abbreviation reverse_alter_style3_entail_wit_3 :: "bool" where
  "reverse_alter_style3_entail_wit_3 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (w::int) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      ((  (sll w l1)
  ** (sll v l2)) |-- (  EX l1_2::(int list). EX l2_2::(int list). EX l2_new::(int list). EX vnext::int. EX vdata::int.
  \<lceil>(l = ((rev l1_2 :: (int list)) @ l2_2))\<rceil>\<^sub>p &&
  \<lceil>(v ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l2_2 = (vdata # l2_new))\<rceil>\<^sub>p
  &&  (sll w l1_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''data'') # INT |-> vdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> vnext)
  ** (sll vnext l2_new)))))"

abbreviation reverse_alter_style3_entail_wit_4 :: "bool" where
  "reverse_alter_style3_entail_wit_4 \<equiv>
    (
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (l2_new::(int list)) (vnext::int) (vdata::int) (v::int) (w::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (vdata # l2_new)) \<longrightarrow>
      ((  (sll w l1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''data'') # INT |-> vdata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (v) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> w)
  ** (sll vnext l2_new)) |-- (  EX l1_2::(int list). EX l2_2::(int list).
  \<lceil>(l = ((rev l1_2 :: (int list)) @ l2_2))\<rceil>\<^sub>p
  &&  (sll v l1_2)
  ** (sll vnext l2_2)))))) \<or>
(
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (l2_new::(int list)) (vdata::int) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (vdata # l2_new)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(l = ((rev (vdata # l1) :: (int list)) @ l2_new))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_alter_style3_entail_wit_4_split_goal_1 :: "bool" where
  "reverse_alter_style3_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (l2_new::(int list)) (vdata::int) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v ~= 0) \<longrightarrow>
      (l2 = (vdata # l2_new)) \<longrightarrow>
      (l = ((rev (vdata # l1) :: (int list)) @ l2_new))))"

abbreviation reverse_alter_style3_return_wit_1 :: "bool" where
  "reverse_alter_style3_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (w::int) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll w l1)
  ** (sll v l2)) |-- (  (sll w (rev l :: (int list)))))))) \<or>
(
(\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll v l2)) |-- (  \<lceil>(l1 = (rev l :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation reverse_alter_style3_return_wit_1_split_goal_1 :: "bool" where
  "reverse_alter_style3_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll v l2)) |-- (  \<lceil>(l1 = (rev l :: (int list)))\<rceil>\<^sub>p))))"

abbreviation reverse_alter_style3_return_wit_1_split_goal_spatial :: "bool" where
  "reverse_alter_style3_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (l1::(int list)) (l2::(int list)) (v::int).
      ((l = ((rev l1 :: (int list)) @ l2)) \<longrightarrow>
      (v = 0) \<longrightarrow>
      ((  (sll v l2)) |-- (  TT && emp ))))"

abbreviation append_safety_wit_1 :: "bool" where
  "append_safety_wit_1 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int).
      ((  ((cenv_variable_address qcp_selected_env ''u'') # PTR |->_)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |->_)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (sll x l1)
  ** (sll y l2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p)))"

abbreviation append_safety_wit_2 :: "bool" where
  "append_safety_wit_2 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (l1a::(int list)) (l1b::(int list)) (t::int) (t_data::int) (t_next::int) (u::int).
      (((l1a @ (t_data # l1b)) = l1) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> t_data)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next)
  ** ((cenv_variable_address qcp_selected_env ''u'') # PTR |-> u)
  ** (sllseg x t l1a)
  ** (sll u l1b)
  ** (sll y l2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation append_entail_wit_1 :: "bool" where
  "append_entail_wit_1 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int).
      ((x ~= 0) \<longrightarrow>
      ((  (sll x l1)
  ** (sll y l2)) |-- (  EX a::int. EX l1n::(int list). EX xn::int.
  \<lceil>(x ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l1 = (a # l1n))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''data'') # INT |-> a)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> xn)
  ** (sll xn l1n)
  ** (sll y l2)))))"

abbreviation append_entail_wit_2 :: "bool" where
  "append_entail_wit_2 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (a::int) (l1n::(int list)) (xn::int).
      ((x ~= 0) \<longrightarrow>
      (l1 = (a # l1n)) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''data'') # INT |-> a)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> xn)
  ** (sll xn l1n)
  ** (sll y l2)) |-- (  EX l1a::(int list). EX l1b::(int list). EX t_data::int. EX t_next::int.
  \<lceil>((l1a @ (t_data # l1b)) = l1)\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(t_next = xn)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''data'') # INT |-> t_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next)
  ** (sllseg x x l1a)
  ** (sll xn l1b)
  ** (sll y l2)))))) \<or>
(
(\<forall> (l1::(int list)) (x::int) (a::int) (l1n::(int list)).
      ((x ~= 0) \<longrightarrow>
      (l1 = (a # l1n)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((([] :: int list) @ l1) = l1)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation append_entail_wit_2_split_goal_1 :: "bool" where
  "append_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l1::(int list)) (x::int) (a::int) (l1n::(int list)).
      ((x ~= 0) \<longrightarrow>
      (l1 = (a # l1n)) \<longrightarrow>
      ((([] :: int list) @ l1) = l1)))"

abbreviation append_entail_wit_3 :: "bool" where
  "append_entail_wit_3 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (l1a::(int list)) (l1b::(int list)) (t::int) (t_data::int) (t_next::int) (u::int).
      ((u ~= 0) \<longrightarrow>
      ((l1a @ (t_data # l1b)) = l1) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> t_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next)
  ** (sllseg x t l1a)
  ** (sll u l1b)
  ** (sll y l2)) |-- (  EX l1a_2::(int list). EX l1b_2::(int list). EX l1b_new::(int list). EX udata::int. EX unext::int. EX t_data_2::int. EX t_next_2::int.
  \<lceil>((l1a_2 @ (t_data_2 # l1b_2)) = l1)\<rceil>\<^sub>p &&
  \<lceil>(t ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(t_next_2 = u)\<rceil>\<^sub>p &&
  \<lceil>(u ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l1b_2 = (udata # l1b_new))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> t_data_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next_2)
  ** (sllseg x t l1a_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''data'') # INT |-> udata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> unext)
  ** (sll unext l1b_new)
  ** (sll y l2)))))"

abbreviation append_entail_wit_4 :: "bool" where
  "append_entail_wit_4 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (l1a::(int list)) (l1b::(int list)) (l1b_new::(int list)) (udata::int) (unext::int) (t::int) (t_data::int) (t_next::int) (u::int).
      (((l1a @ (t_data # l1b)) = l1) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      (u ~= 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (l1b = (udata # l1b_new)) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> t_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next)
  ** (sllseg x t l1a)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''data'') # INT |-> udata)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> unext)
  ** (sll unext l1b_new)
  ** (sll y l2)) |-- (  EX l1a_2::(int list). EX l1b_2::(int list). EX t_data_2::int. EX t_next_2::int.
  \<lceil>((l1a_2 @ (t_data_2 # l1b_2)) = l1)\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(u ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(t_next_2 = unext)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''data'') # INT |-> t_data_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next_2)
  ** (sllseg x u l1a_2)
  ** (sll unext l1b_2)
  ** (sll y l2)))))) \<or>
(
(\<forall> (l1::(int list)) (x::int) (l1a::(int list)) (l1b::(int list)) (l1b_new::(int list)) (udata::int) (t::int) (t_data::int) (t_next::int) (u::int).
      ((t_data <= INT_MAX) \<longrightarrow>
      (t_data >= INT_MIN) \<longrightarrow>
      ((l1a @ (t_data # l1b)) = l1) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      (u ~= 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (l1b = (udata # l1b_new)) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> t_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next)
  ** (sllseg x t l1a)) |-- (  EX l1a_2::(int list).
  \<lceil>((l1a_2 @ (udata # l1b_new)) = l1)\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(u ~= 0)\<rceil>\<^sub>p
  &&  (sllseg x u l1a_2))))))"

abbreviation append_return_wit_1 :: "bool" where
  "append_return_wit_1 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (l1a::(int list)) (l1b::(int list)) (t::int) (t_data::int) (t_next::int) (u::int).
      ((u = 0) \<longrightarrow>
      ((l1a @ (t_data # l1b)) = l1) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> t_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y)
  ** (sllseg x t l1a)
  ** (sll u l1b)
  ** (sll y l2)) |-- (  (sll x (l1 @ l2))))))) \<or>
(
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (l1a::(int list)) (l1b::(int list)) (t::int) (t_data::int) (t_next::int) (u::int).
      ((t_data <= INT_MAX) \<longrightarrow>
      (t_data >= INT_MIN) \<longrightarrow>
      (u = 0) \<longrightarrow>
      ((l1a @ (t_data # l1b)) = l1) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> t_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y)
  ** (sllseg x t l1a)
  ** (sll u l1b)
  ** (sll y l2)) |-- (  EX x_2::int. EX l0::(int list). EX y_2::int.
  \<lceil>(x ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((l1 @ l2) = (x_2 # l0))\<rceil>\<^sub>p
  &&  (sll y_2 l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x_2))))))"

abbreviation append_return_wit_2 :: "bool" where
  "append_return_wit_2 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int).
      ((x = 0) \<longrightarrow>
      ((  (sll x l1)
  ** (sll y l2)) |-- (  (sll y (l1 @ l2))))))) \<or>
(
(\<forall> (l1::(int list)) (l2::(int list)) (x::int).
      ((x = 0) \<longrightarrow>
      ((  (sll x l1)) |-- (  \<lceil>(l2 = (l1 @ l2))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation append_return_wit_2_split_goal_1 :: "bool" where
  "append_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int).
      ((x = 0) \<longrightarrow>
      ((  (sll x l1)) |-- (  \<lceil>(l2 = (l1 @ l2))\<rceil>\<^sub>p))))"

abbreviation append_return_wit_2_split_goal_spatial :: "bool" where
  "append_return_wit_2_split_goal_spatial \<equiv>
    (\<forall> (l1::(int list)) (x::int).
      ((x = 0) \<longrightarrow>
      ((  (sll x l1)) |-- (  TT && emp ))))"

abbreviation append_long_safety_wit_1 :: "bool" where
  "append_long_safety_wit_1 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int).
      ((  ((cenv_variable_address qcp_selected_env ''u'') # PTR |->_)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |->_)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (sll x l1)
  ** (sll y l2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p)))"

abbreviation append_long_safety_wit_2 :: "bool" where
  "append_long_safety_wit_2 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (a::int) (l1b::(int list)) (xn::int).
      ((x ~= 0) \<longrightarrow>
      (l1 = (a # l1b)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |->_)
  ** ((cenv_variable_address qcp_selected_env ''u'') # PTR |-> xn)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''data'') # INT |-> a)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> xn)
  ** (sll xn l1b)
  ** (sll y l2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation append_long_safety_wit_3 :: "bool" where
  "append_long_safety_wit_3 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (l1a::(int list)) (b::int) (l1c::(int list)) (t::int) (t_next::int) (u::int).
      (((l1a @ (b # l1c)) = l1) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> b)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next)
  ** ((cenv_variable_address qcp_selected_env ''u'') # PTR |-> u)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (sllseg x t l1a)
  ** (sll u l1c)
  ** (sll y l2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation append_long_entail_wit_1 :: "bool" where
  "append_long_entail_wit_1 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int).
      ((x ~= 0) \<longrightarrow>
      ((  (sll x l1)
  ** (sll y l2)) |-- (  EX a::int. EX l1b::(int list). EX xn::int.
  \<lceil>(x ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l1 = (a # l1b))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''data'') # INT |-> a)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> xn)
  ** (sll xn l1b)
  ** (sll y l2)))))"

abbreviation append_long_entail_wit_2 :: "bool" where
  "append_long_entail_wit_2 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (a::int) (l1b::(int list)) (xn::int).
      ((xn ~= 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (l1 = (a # l1b)) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''data'') # INT |-> a)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> xn)
  ** (sll xn l1b)
  ** (sll y l2)) |-- (  EX l1a::(int list). EX b::int. EX l1c::(int list). EX t_next::int.
  \<lceil>((l1a @ (b # l1c)) = l1)\<rceil>\<^sub>p &&
  \<lceil>(t_next = xn)\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''data'') # INT |-> b)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next)
  ** (sllseg x x l1a)
  ** (sll xn l1c)
  ** (sll y l2)))))) \<or>
(
(\<forall> (l1::(int list)) (x::int) (a::int) (l1b::(int list)) (xn::int).
      ((xn ~= 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (l1 = (a # l1b)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((([] :: int list) @ l1) = l1)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation append_long_entail_wit_2_split_goal_1 :: "bool" where
  "append_long_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l1::(int list)) (x::int) (a::int) (l1b::(int list)) (xn::int).
      ((xn ~= 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (l1 = (a # l1b)) \<longrightarrow>
      ((([] :: int list) @ l1) = l1)))"

abbreviation append_long_entail_wit_3 :: "bool" where
  "append_long_entail_wit_3 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (l1a::(int list)) (b::int) (l1c::(int list)) (t::int) (t_next::int) (u::int).
      ((u ~= 0) \<longrightarrow>
      ((l1a @ (b # l1c)) = l1) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> b)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next)
  ** (sllseg x t l1a)
  ** (sll u l1c)
  ** (sll y l2)) |-- (  EX l1a_2::(int list). EX b_2::int. EX l1c_2::(int list). EX l1d::(int list). EX c::int. EX un::int. EX t_next_2::int.
  \<lceil>((l1a_2 @ (b_2 # l1c_2)) = l1)\<rceil>\<^sub>p &&
  \<lceil>(t_next_2 = u)\<rceil>\<^sub>p &&
  \<lceil>(t ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(u ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l1c_2 = (c # l1d))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> b_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''data'') # INT |-> c)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> un)
  ** (sllseg x t l1a_2)
  ** (sll un l1d)
  ** (sll y l2)))))"

abbreviation append_long_entail_wit_4 :: "bool" where
  "append_long_entail_wit_4 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (l1a::(int list)) (b::int) (l1c::(int list)) (l1d::(int list)) (c::int) (un::int) (t::int) (t_next::int) (u::int).
      (((l1a @ (b # l1c)) = l1) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (u ~= 0) \<longrightarrow>
      (l1c = (c # l1d)) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> b)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''data'') # INT |-> c)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> un)
  ** (sllseg x t l1a)
  ** (sll un l1d)
  ** (sll y l2)) |-- (  EX l1a_2::(int list). EX b_2::int. EX l1c_2::(int list). EX t_next_2::int.
  \<lceil>((l1a_2 @ (b_2 # l1c_2)) = l1)\<rceil>\<^sub>p &&
  \<lceil>(t_next_2 = un)\<rceil>\<^sub>p &&
  \<lceil>(u ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''data'') # INT |-> b_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (u) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next_2)
  ** (sllseg x u l1a_2)
  ** (sll un l1c_2)
  ** (sll y l2)))))) \<or>
(
(\<forall> (l1::(int list)) (x::int) (l1a::(int list)) (b::int) (l1c::(int list)) (l1d::(int list)) (c::int) (t::int) (t_next::int) (u::int).
      ((b <= INT_MAX) \<longrightarrow>
      (b >= INT_MIN) \<longrightarrow>
      ((l1a @ (b # l1c)) = l1) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (u ~= 0) \<longrightarrow>
      (l1c = (c # l1d)) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> b)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> t_next)
  ** (sllseg x t l1a)) |-- (  EX l1a_2::(int list).
  \<lceil>((l1a_2 @ (c # l1d)) = l1)\<rceil>\<^sub>p &&
  \<lceil>(u ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p
  &&  (sllseg x u l1a_2))))))"

abbreviation append_long_return_wit_1 :: "bool" where
  "append_long_return_wit_1 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (l1a::(int list)) (b::int) (l1c::(int list)) (t::int) (t_next::int) (u::int).
      ((u = 0) \<longrightarrow>
      ((l1a @ (b # l1c)) = l1) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> b)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y)
  ** (sllseg x t l1a)
  ** (sll u l1c)
  ** (sll y l2)) |-- (  (sll x (l1 @ l2))))))) \<or>
(
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (l1a::(int list)) (b::int) (l1c::(int list)) (t::int) (t_next::int) (u::int).
      ((b <= INT_MAX) \<longrightarrow>
      (b >= INT_MIN) \<longrightarrow>
      (u = 0) \<longrightarrow>
      ((l1a @ (b # l1c)) = l1) \<longrightarrow>
      (t_next = u) \<longrightarrow>
      (t ~= 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''data'') # INT |-> b)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (t) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y)
  ** (sllseg x t l1a)
  ** (sll u l1c)
  ** (sll y l2)) |-- (  EX x_2::int. EX l0::(int list). EX y_2::int.
  \<lceil>(x ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((l1 @ l2) = (x_2 # l0))\<rceil>\<^sub>p
  &&  (sll y_2 l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x_2))))))"

abbreviation append_long_return_wit_2 :: "bool" where
  "append_long_return_wit_2 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int) (a::int) (l1b::(int list)) (xn::int).
      ((xn = 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (l1 = (a # l1b)) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''data'') # INT |-> a)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (x) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y)
  ** (sll xn l1b)
  ** (sll y l2)) |-- (  (sll x (l1 @ l2))))))) \<or>
(
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (a::int) (l1b::(int list)) (xn::int).
      ((xn = 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (l1 = (a # l1b)) \<longrightarrow>
      ((  (sll xn l1b)) |-- (  \<lceil>((l1 @ l2) = (a # l2))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation append_long_return_wit_2_split_goal_1 :: "bool" where
  "append_long_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int) (a::int) (l1b::(int list)) (xn::int).
      ((xn = 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (l1 = (a # l1b)) \<longrightarrow>
      ((  (sll xn l1b)) |-- (  \<lceil>((l1 @ l2) = (a # l2))\<rceil>\<^sub>p))))"

abbreviation append_long_return_wit_2_split_goal_spatial :: "bool" where
  "append_long_return_wit_2_split_goal_spatial \<equiv>
    (\<forall> (l1::(int list)) (x::int) (a::int) (l1b::(int list)) (xn::int).
      ((xn = 0) \<longrightarrow>
      (x ~= 0) \<longrightarrow>
      (l1 = (a # l1b)) \<longrightarrow>
      ((  (sll xn l1b)) |-- (  TT && emp ))))"

abbreviation append_long_return_wit_3 :: "bool" where
  "append_long_return_wit_3 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int).
      ((x = 0) \<longrightarrow>
      ((  (sll x l1)
  ** (sll y l2)) |-- (  (sll y (l1 @ l2))))))) \<or>
(
(\<forall> (l1::(int list)) (l2::(int list)) (x::int).
      ((x = 0) \<longrightarrow>
      ((  (sll x l1)) |-- (  \<lceil>(l2 = (l1 @ l2))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation append_long_return_wit_3_split_goal_1 :: "bool" where
  "append_long_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (x::int).
      ((x = 0) \<longrightarrow>
      ((  (sll x l1)) |-- (  \<lceil>(l2 = (l1 @ l2))\<rceil>\<^sub>p))))"

abbreviation append_long_return_wit_3_split_goal_spatial :: "bool" where
  "append_long_return_wit_3_split_goal_spatial \<equiv>
    (\<forall> (l1::(int list)) (x::int).
      ((x = 0) \<longrightarrow>
      ((  (sll x l1)) |-- (  TT && emp ))))"

abbreviation append_2p_entail_wit_1 :: "bool" where
  "append_2p_entail_wit_1 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (x::int) (y::int).
      ((  (sll x l1)
  ** (sll y l2)) |-- (  EX l1a::(int list). EX l1b::(int list).
  \<lceil>((l1a @ l1b) = l1)\<rceil>\<^sub>p
  &&  (sllbseg (cenv_variable_address qcp_selected_env ''x'') (cenv_variable_address qcp_selected_env ''x'') l1a)
  ** (sll x l1b)
  ** (sll y l2))))) \<or>
(
(\<forall> (l1::(int list)).
      ((  TT && emp ) |-- (  EX l1a::(int list).
  \<lceil>((l1a @ l1) = l1)\<rceil>\<^sub>p
  &&  (sllbseg (cenv_variable_address qcp_selected_env ''x'') (cenv_variable_address qcp_selected_env ''x'') l1a)))))"

abbreviation append_2p_entail_wit_2 :: "bool" where
  "append_2p_entail_wit_2 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (y::int) (l1a::(int list)) (l1b::(int list)) (ptv::int) (ptvv::int).
      (((l1a @ l1b) = l1) \<longrightarrow>
      (ptvv ~= 0) \<longrightarrow>
      ((  (ptv # PTR |-> ptvv)
  ** (sllbseg (cenv_variable_address qcp_selected_env ''x'') ptv l1a)
  ** (sll ptvv l1b)
  ** (sll y l2)) |-- (  EX l1a_2::(int list). EX l1b_2::(int list). EX ptvv_2::int.
  \<lceil>((l1a_2 @ l1b_2) = l1)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (ptvv) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> ptvv_2)
  ** (sllbseg (cenv_variable_address qcp_selected_env ''x'') (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (ptvv) (COT_base (FET_struct ''list'')) ''next'') l1a_2)
  ** (sll ptvv_2 l1b_2)
  ** (sll y l2)))))) \<or>
(
(\<forall> (l1::(int list)) (l1a::(int list)) (l1b::(int list)) (ptv::int) (ptvv::int) (x::int) (l0::(int list)).
      ((x <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (l1b = (x # l0)) \<longrightarrow>
      ((l1a @ l1b) = l1) \<longrightarrow>
      (ptvv ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (ptvv) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** (ptv # PTR |-> ptvv)
  ** (sllbseg (cenv_variable_address qcp_selected_env ''x'') ptv l1a)) |-- (  EX l1a_2::(int list).
  \<lceil>((l1a_2 @ l0) = l1)\<rceil>\<^sub>p
  &&  (sllbseg (cenv_variable_address qcp_selected_env ''x'') (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (ptvv) (COT_base (FET_struct ''list'')) ''next'') l1a_2))))))"

abbreviation append_2p_entail_wit_3 :: "bool" where
  "append_2p_entail_wit_3 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (y::int) (l1a::(int list)) (l1b::(int list)) (ptv::int) (ptvv::int).
      (((l1a @ l1b) = l1) \<longrightarrow>
      (ptvv = 0) \<longrightarrow>
      ((  (ptv # PTR |-> y)
  ** (sllbseg (cenv_variable_address qcp_selected_env ''x'') ptv l1a)
  ** (sll ptvv l1b)
  ** (sll y l2)) |-- (  EX presv::int.
  ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> presv)
  ** (sllseg presv y l1)
  ** (sll y l2)))))) \<or>
(
(\<forall> (l1::(int list)) (y::int) (l1a::(int list)) (l1b::(int list)) (ptv::int) (ptvv::int).
      (((l1a @ l1b) = l1) \<longrightarrow>
      (ptvv = 0) \<longrightarrow>
      ((  (ptv # PTR |-> y)
  ** (sllbseg (cenv_variable_address qcp_selected_env ''x'') ptv l1a)
  ** (sll ptvv l1b)) |-- (  EX presv::int.
  ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> presv)
  ** (sllseg presv y l1))))))"

abbreviation append_2p_return_wit_1 :: "bool" where
  "append_2p_return_wit_1 \<equiv>
    (
(\<forall> (l1::(int list)) (l2::(int list)) (y::int) (presv::int).
      ((  (sllseg presv y l1)
  ** (sll y l2)) |-- (  (sll presv (l1 @ l2)))))) \<or>
(
(\<forall> (l1::(int list)) (l2::(int list)) (y::int) (presv::int).
      ((  (sllseg presv y l1)
  ** (sll y l2)) |-- (  (sll presv (l1 @ l2))))))"

abbreviation append_2p_return_wit_1_split_goal_spatial :: "bool" where
  "append_2p_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l1::(int list)) (l2::(int list)) (y::int) (presv::int).
      ((  (sllseg presv y l1)
  ** (sll y l2)) |-- (  (sll presv (l1 @ l2)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["rev", "INT_MIN", "INT_MAX", "Zlength", "sllbseg", "sllseg", "(#)", "[]", "sll"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + sll_goal_Operations  + qcp_strategy_1: sll_strategy_goal.sll_Strategy_Correct 
+
  assumes proof_of_length_safety_wit_1: "length_safety_wit_1"
  and proof_of_length_safety_wit_2: "length_safety_wit_2"
  and proof_of_length_safety_wit_3: "length_safety_wit_3"
  and proof_of_length_entail_wit_1: "length_entail_wit_1"
  and proof_of_length_entail_wit_2: "length_entail_wit_2"
  and proof_of_length_entail_wit_3: "length_entail_wit_3"
  and proof_of_length_return_wit_1: "length_return_wit_1"
  and proof_of_reverse_safety_wit_1: "reverse_safety_wit_1"
  and proof_of_reverse_entail_wit_1: "reverse_entail_wit_1"
  and proof_of_reverse_entail_wit_2: "reverse_entail_wit_2"
  and proof_of_reverse_entail_wit_3: "reverse_entail_wit_3"
  and proof_of_reverse_return_wit_1: "reverse_return_wit_1"
  and proof_of_reverse_alter_style1_safety_wit_1: "reverse_alter_style1_safety_wit_1"
  and proof_of_reverse_alter_style1_entail_wit_1: "reverse_alter_style1_entail_wit_1"
  and proof_of_reverse_alter_style1_entail_wit_2: "reverse_alter_style1_entail_wit_2"
  and proof_of_reverse_alter_style1_entail_wit_3: "reverse_alter_style1_entail_wit_3"
  and proof_of_reverse_alter_style1_return_wit_1: "reverse_alter_style1_return_wit_1"
  and proof_of_reverse_alter_style2_safety_wit_1: "reverse_alter_style2_safety_wit_1"
  and proof_of_reverse_alter_style2_entail_wit_1: "reverse_alter_style2_entail_wit_1"
  and proof_of_reverse_alter_style2_entail_wit_2: "reverse_alter_style2_entail_wit_2"
  and proof_of_reverse_alter_style2_entail_wit_3: "reverse_alter_style2_entail_wit_3"
  and proof_of_reverse_alter_style2_return_wit_1: "reverse_alter_style2_return_wit_1"
  and proof_of_reverse_alter_style3_safety_wit_1: "reverse_alter_style3_safety_wit_1"
  and proof_of_reverse_alter_style3_entail_wit_1: "reverse_alter_style3_entail_wit_1"
  and proof_of_reverse_alter_style3_entail_wit_2: "reverse_alter_style3_entail_wit_2"
  and proof_of_reverse_alter_style3_entail_wit_3: "reverse_alter_style3_entail_wit_3"
  and proof_of_reverse_alter_style3_entail_wit_4: "reverse_alter_style3_entail_wit_4"
  and proof_of_reverse_alter_style3_return_wit_1: "reverse_alter_style3_return_wit_1"
  and proof_of_append_safety_wit_1: "append_safety_wit_1"
  and proof_of_append_safety_wit_2: "append_safety_wit_2"
  and proof_of_append_entail_wit_1: "append_entail_wit_1"
  and proof_of_append_entail_wit_2: "append_entail_wit_2"
  and proof_of_append_entail_wit_3: "append_entail_wit_3"
  and proof_of_append_entail_wit_4: "append_entail_wit_4"
  and proof_of_append_return_wit_1: "append_return_wit_1"
  and proof_of_append_return_wit_2: "append_return_wit_2"
  and proof_of_append_long_safety_wit_1: "append_long_safety_wit_1"
  and proof_of_append_long_safety_wit_2: "append_long_safety_wit_2"
  and proof_of_append_long_safety_wit_3: "append_long_safety_wit_3"
  and proof_of_append_long_entail_wit_1: "append_long_entail_wit_1"
  and proof_of_append_long_entail_wit_2: "append_long_entail_wit_2"
  and proof_of_append_long_entail_wit_3: "append_long_entail_wit_3"
  and proof_of_append_long_entail_wit_4: "append_long_entail_wit_4"
  and proof_of_append_long_return_wit_1: "append_long_return_wit_1"
  and proof_of_append_long_return_wit_2: "append_long_return_wit_2"
  and proof_of_append_long_return_wit_3: "append_long_return_wit_3"
  and proof_of_append_2p_entail_wit_1: "append_2p_entail_wit_1"
  and proof_of_append_2p_entail_wit_2: "append_2p_entail_wit_2"
  and proof_of_append_2p_entail_wit_3: "append_2p_entail_wit_3"
  and proof_of_append_2p_return_wit_1: "append_2p_return_wit_1"

end
