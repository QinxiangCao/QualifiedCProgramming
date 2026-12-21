theory P010_48A_rock_paper_scissors_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "Strategy_array2_ext.Array2_ExtLib" "P010_48A_rock_paper_scissors_lib" "Strategy_string.string_strategy_goal" "Strategy_array2.array2_strategy_goal" "Strategy_array2_char.array2_char_strategy_goal" "Strategy_array2_ext.array2_ext_strategy_goal" "P010_48A_rock_paper_scissors_c_program"
begin

named_theorems P010_48A_rock_paper_scissors_goal_vc_proofs "Primary VC proofs"

locale P010_48A_rock_paper_scissors_goal_Operations = QCP32BE_Operations  + CEnv P010_48A_rock_paper_scissors_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> P010_48A_rock_paper_scissors_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation beats_safety_wit_1 :: "bool" where
  "beats_safety_wit_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int).
      ((0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''ac''))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_2 :: "bool" where
  "beats_safety_wit_2 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      ((0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''bc''))
  ** (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_3 :: "bool" where
  "beats_safety_wit_3 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      ((0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(114 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 114)\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_4 :: "bool" where
  "beats_safety_wit_4 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(115 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 115)\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_5 :: "bool" where
  "beats_safety_wit_5 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(115 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 115)\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_6 :: "bool" where
  "beats_safety_wit_6 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(115 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 115)\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_7 :: "bool" where
  "beats_safety_wit_7 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_8 :: "bool" where
  "beats_safety_wit_8 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(112 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 112)\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_9 :: "bool" where
  "beats_safety_wit_9 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(112 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 112)\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_10 :: "bool" where
  "beats_safety_wit_10 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(112 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 112)\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_11 :: "bool" where
  "beats_safety_wit_11 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(112 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 112)\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_12 :: "bool" where
  "beats_safety_wit_12 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_13 :: "bool" where
  "beats_safety_wit_13 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation beats_safety_wit_14 :: "bool" where
  "beats_safety_wit_14 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(114 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 114)\<rceil>\<^sub>p))))"

abbreviation beats_return_wit_1 :: "bool" where
  "beats_return_wit_1 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(((1::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(((1::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id722::int. (((0 <= row_id722) & (row_id722 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id722 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id722 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id722 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id723::int. (((0 <= col_id723) & (col_id723 < (Zlength (Znth row_id722 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id723 (Znth row_id722 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id723 (Znth row_id722 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id722 players ([] :: int list) :: (int list))) (Znth row_id722 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((1::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem))))))"

abbreviation beats_return_wit_1_split_goal_1 :: "bool" where
  "beats_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((1::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p))))"

abbreviation beats_return_wit_1_split_goal_spatial :: "bool" where
  "beats_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation beats_return_wit_2 :: "bool" where
  "beats_return_wit_2 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(((1::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(((1::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id730::int. (((0 <= row_id730) & (row_id730 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id730 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id730 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id730 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id731::int. (((0 <= col_id731) & (col_id731 < (Zlength (Znth row_id730 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id731 (Znth row_id730 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id731 (Znth row_id730 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id730 players ([] :: int list) :: (int list))) (Znth row_id730 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((1::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem))))))"

abbreviation beats_return_wit_2_split_goal_1 :: "bool" where
  "beats_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((1::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p))))"

abbreviation beats_return_wit_2_split_goal_spatial :: "bool" where
  "beats_return_wit_2_split_goal_spatial \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation beats_return_wit_3 :: "bool" where
  "beats_return_wit_3 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(((0::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id738::int. (((0 <= row_id738) & (row_id738 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id738 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id738 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id738 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id739::int. (((0 <= col_id739) & (col_id739 < (Zlength (Znth row_id738 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id739 (Znth row_id738 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id739 (Znth row_id738 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id738 players ([] :: int list) :: (int list))) (Znth row_id738 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem))))))"

abbreviation beats_return_wit_3_split_goal_1 :: "bool" where
  "beats_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p))))"

abbreviation beats_return_wit_3_split_goal_spatial :: "bool" where
  "beats_return_wit_3_split_goal_spatial \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation beats_return_wit_4 :: "bool" where
  "beats_return_wit_4 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(((1::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(((1::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id746::int. (((0 <= row_id746) & (row_id746 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id746 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id746 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id746 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id747::int. (((0 <= col_id747) & (col_id747 < (Zlength (Znth row_id746 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id747 (Znth row_id746 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id747 (Znth row_id746 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id746 players ([] :: int list) :: (int list))) (Znth row_id746 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((1::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem))))))"

abbreviation beats_return_wit_4_split_goal_1 :: "bool" where
  "beats_return_wit_4_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((1::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p))))"

abbreviation beats_return_wit_4_split_goal_spatial :: "bool" where
  "beats_return_wit_4_split_goal_spatial \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation beats_return_wit_5 :: "bool" where
  "beats_return_wit_5 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(((0::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id754::int. (((0 <= row_id754) & (row_id754 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id754 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id754 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id754 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id755::int. (((0 <= col_id755) & (col_id755 < (Zlength (Znth row_id754 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id755 (Znth row_id754 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id755 (Znth row_id754 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id754 players ([] :: int list) :: (int list))) (Znth row_id754 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem))))))"

abbreviation beats_return_wit_5_split_goal_1 :: "bool" where
  "beats_return_wit_5_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p))))"

abbreviation beats_return_wit_5_split_goal_spatial :: "bool" where
  "beats_return_wit_5_split_goal_spatial \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation beats_return_wit_6 :: "bool" where
  "beats_return_wit_6 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(((0::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id762::int. (((0 <= row_id762) & (row_id762 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id762 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id762 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id762 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id763::int. (((0 <= col_id763) & (col_id763 < (Zlength (Znth row_id762 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id763 (Znth row_id762 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id763 (Znth row_id762 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id762 players ([] :: int list) :: (int list))) (Znth row_id762 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem))))))"

abbreviation beats_return_wit_6_split_goal_1 :: "bool" where
  "beats_return_wit_6_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p))))"

abbreviation beats_return_wit_6_split_goal_spatial :: "bool" where
  "beats_return_wit_6_split_goal_spatial \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation beats_return_wit_7 :: "bool" where
  "beats_return_wit_7 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(((0::int) ~= 0) \<longrightarrow> (Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id770::int. (((0 <= row_id770) & (row_id770 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id770 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id770 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id770 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id771::int. (((0 <= col_id771) & (col_id771 < (Zlength (Znth row_id770 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id771 (Znth row_id770 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id771 (Znth row_id770 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id770 players ([] :: int list) :: (int list))) (Znth row_id770 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem))))))"

abbreviation beats_return_wit_7_split_goal_1 :: "bool" where
  "beats_return_wit_7_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  \<lceil>(((0::int) = 0) \<longrightarrow> ~((Beats (Znth ia players ([] :: int list) :: (int list)) (Znth ib players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p))))"

abbreviation beats_return_wit_7_split_goal_spatial :: "bool" where
  "beats_return_wit_7_split_goal_spatial \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      (((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) ~= 112) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) = 115) \<longrightarrow>
      ((Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) ~= 114) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ib (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) :: ((int option) list)) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) :: (((int option) list) list)))) |-- (  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation beats_partial_solve_wit_1_pure :: "bool" where
  "beats_partial_solve_wit_1_pure \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      ((0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''ac''))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(Array2.mixed_def (Znth ia game_mem default__List__App_option_Z) (0::int))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      ((ib <= INT_MAX) \<longrightarrow>
      (ia <= INT_MAX) \<longrightarrow>
      (ib >= INT_MIN) \<longrightarrow>
      (ia >= INT_MIN) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id778::int. (((0 <= row_id778) & (row_id778 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id778 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id778 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id778 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id779::int. (((0 <= col_id779) & (col_id779 < (Zlength (Znth row_id778 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id779 (Znth row_id778 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id779 (Znth row_id778 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id778 players ([] :: int list) :: (int list))) (Znth row_id778 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''ac''))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(Array2.mixed_def (Znth ia game_mem default__List__App_option_Z) (0::int))\<rceil>\<^sub>p)))))"

abbreviation beats_partial_solve_wit_1_pure_split_goal_1 :: "bool" where
  "beats_partial_solve_wit_1_pure_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      ((ib <= INT_MAX) \<longrightarrow>
      (ia <= INT_MAX) \<longrightarrow>
      (ib >= INT_MIN) \<longrightarrow>
      (ia >= INT_MIN) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''ac''))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(Array2.mixed_def (Znth ia game_mem default__List__App_option_Z) (0::int))\<rceil>\<^sub>p))))"

abbreviation beats_partial_solve_wit_1_aux :: "bool" where
  "beats_partial_solve_wit_1_aux \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      ((0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(0 <= ia)\<rceil>\<^sub>p &&
  \<lceil>(ia < 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ib)\<rceil>\<^sub>p &&
  \<lceil>(ib < 3)\<rceil>\<^sub>p &&
  \<lceil>(ia ~= ib)\<rceil>\<^sub>p &&
  \<lceil>((Zlength players) = 3)\<rceil>\<^sub>p &&
  \<lceil>(Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength game_mem) = 3)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id784::int. (((0 <= row_id784) & (row_id784 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id784 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id784 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id784 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id785::int. (((0 <= col_id785) & (col_id785 < (Zlength (Znth row_id784 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id785 (Znth row_id784 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id785 (Znth row_id784 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id784 players ([] :: int list) :: (int list))) (Znth row_id784 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p
  &&  (store_char ((g + (ia * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 16))) + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (CharArray.mixed_missing_i (g + (ia * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 16))) (0::int) (0::int) (16::int) (Znth ia game_mem default__List__App_option_Z))
  ** (CharArray2.mixed_missing_i g ia (0::int) (3::int) (16::int) game_mem)))))"

abbreviation beats_partial_solve_wit_1 :: "bool" where
  "beats_partial_solve_wit_1 \<equiv>
    (beats_partial_solve_wit_1_pure) \<longrightarrow> (beats_partial_solve_wit_1_aux)"

abbreviation beats_partial_solve_wit_2_pure :: "bool" where
  "beats_partial_solve_wit_2_pure \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      ((0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''bc''))
  ** (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(Array2.mixed_def (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      ((ib <= INT_MAX) \<longrightarrow>
      (ia <= INT_MAX) \<longrightarrow>
      (ib >= INT_MIN) \<longrightarrow>
      (ia >= INT_MIN) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id788::int. (((0 <= row_id788) & (row_id788 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id788 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id788 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id788 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id789::int. (((0 <= col_id789) & (col_id789 < (Zlength (Znth row_id788 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id789 (Znth row_id788 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id789 (Znth row_id788 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id788 players ([] :: int list) :: (int list))) (Znth row_id788 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''bc''))
  ** (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(Array2.mixed_def (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int))\<rceil>\<^sub>p)))))"

abbreviation beats_partial_solve_wit_2_pure_split_goal_1 :: "bool" where
  "beats_partial_solve_wit_2_pure_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      ((ib <= INT_MAX) \<longrightarrow>
      (ia <= INT_MAX) \<longrightarrow>
      (ib >= INT_MIN) \<longrightarrow>
      (ia >= INT_MIN) \<longrightarrow>
      (0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''bc''))
  ** (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)))
  ** (store_char (cenv_variable_address qcp_selected_env ''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''ia'') # INT |-> ia)
  ** ((cenv_variable_address qcp_selected_env ''ib'') # INT |-> ib)) |-- (  \<lceil>(Array2.mixed_def (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int))\<rceil>\<^sub>p))))"

abbreviation beats_partial_solve_wit_2_aux :: "bool" where
  "beats_partial_solve_wit_2_aux \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (ia::int) (ib::int) default__List__App_option_Z.
      ((0 <= ia) \<longrightarrow>
      (ia < 3) \<longrightarrow>
      (0 <= ib) \<longrightarrow>
      (ib < 3) \<longrightarrow>
      (ia ~= ib) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row players ([] :: int list) :: (int list)))) & ((Zlength (Znth row players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)))) |-- (  \<lceil>(0 <= ia)\<rceil>\<^sub>p &&
  \<lceil>(ia < 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ib)\<rceil>\<^sub>p &&
  \<lceil>(ib < 3)\<rceil>\<^sub>p &&
  \<lceil>(ia ~= ib)\<rceil>\<^sub>p &&
  \<lceil>((Zlength players) = 3)\<rceil>\<^sub>p &&
  \<lceil>(Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength game_mem) = 3)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id794::int. (((0 <= row_id794) & (row_id794 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id794 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id794 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id794 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id795::int. (((0 <= col_id795) & (col_id795 < (Zlength (Znth row_id794 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id795 (Znth row_id794 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id795 (Znth row_id794 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id794 players ([] :: int list) :: (int list))) (Znth row_id794 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p
  &&  (store_char ((g + (ib * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 16))) + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (CharArray.mixed_missing_i (g + (ib * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 16))) (0::int) (0::int) (16::int) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z))
  ** (CharArray2.mixed_missing_i g ib (0::int) (3::int) (16::int) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)))))))"

abbreviation beats_partial_solve_wit_2 :: "bool" where
  "beats_partial_solve_wit_2 \<equiv>
    (beats_partial_solve_wit_2_pure) \<longrightarrow> (beats_partial_solve_wit_2_aux)"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int).
      (((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < 3)) \<longrightarrow> (((((Zlength (Znth i players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth i game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j::int. (((0 <= j) & (j < (Zlength (Znth i players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth j (Znth i game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j (Znth i players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth i players ([] :: int list) :: (int list))) (Znth i game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(((i + 1) ~= (INT_MIN)) | ((3::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((3::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(((i + 2) ~= (INT_MIN)) | ((3::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((3::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 2))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int) (retval_2::int).
      ((retval_2 ~= 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int) (retval_2::int).
      ((i = 0) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(70 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 70)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int) (retval_2::int).
      ((i ~= 0) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int) (retval_2::int).
      ((i = 1) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(77 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 77)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int) (retval_2::int).
      ((i ~= 1) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(83 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 83)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i >= 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(63 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 63)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_19 :: "bool" where
  "solver_safety_wit_19 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int) (retval_2::int).
      ((retval_2 = 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_20 :: "bool" where
  "solver_safety_wit_20 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int) (retval_2::int).
      ((retval_2 = 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int).
      (((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < 3)) \<longrightarrow> (((((Zlength (Znth i players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth i game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j::int. (((0 <= j) & (j < (Zlength (Znth i players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth j (Znth i game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j (Znth i players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth i players ([] :: int list) :: (int list))) (Znth i game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 3)\<rceil>\<^sub>p &&
  \<lceil>((Zlength players) = 3)\<rceil>\<^sub>p &&
  \<lceil>(Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength game_mem) = 3)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list)))))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)).
      (((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> i_id860::int. (((0 <= i_id860) & (i_id860 < 3)) \<longrightarrow> (((((Zlength (Znth i_id860 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth i_id860 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id861::int. (((0 <= j_id861) & (j_id861 < (Zlength (Znth i_id860 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth j_id861 (Znth i_id860 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id861 (Znth i_id860 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth i_id860 players ([] :: int list) :: (int list))) (Znth i_id860 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id862::int. (((0 <= k_id862) & (k_id862 < 0)) \<longrightarrow> ~(((Beats (Znth k_id862 players ([] :: int list) :: (int list)) (Znth ((k_id862 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id862 players ([] :: int list) :: (int list)) (Znth ((k_id862 + 2) % 3) players ([] :: int list) :: (int list)))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)).
      (((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < 3)) \<longrightarrow> (((((Zlength (Znth i players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth i game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j::int. (((0 <= j) & (j < (Zlength (Znth i players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth j (Znth i game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j (Znth i players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth i players ([] :: int list) :: (int list))) (Znth i game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list)))))))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= 3)\<rceil>\<^sub>p &&
  \<lceil>((Zlength players) = 3)\<rceil>\<^sub>p &&
  \<lceil>(Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength game_mem) = 3)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id869::int. (((0 <= row_id869) & (row_id869 < 3)) \<longrightarrow> (((((Zlength (Znth row_id869 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id869 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id870::int. (((0 <= col_id870) & (col_id870 < (Zlength (Znth row_id869 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id870 (Znth row_id869 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id870 (Znth row_id869 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id869 players ([] :: int list) :: (int list))) (Znth row_id869 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id871::int. (((0 <= k_id871) & (k_id871 < (i + 1))) \<longrightarrow> ~(((Beats (Znth k_id871 players ([] :: int list) :: (int list)) (Znth ((k_id871 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id871 players ([] :: int list) :: (int list)) (Znth ((k_id871 + 2) % 3) players ([] :: int list) :: (int list)))))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int) (retval_2::int).
      ((retval_2 = 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= 3)\<rceil>\<^sub>p &&
  \<lceil>((Zlength players) = 3)\<rceil>\<^sub>p &&
  \<lceil>(Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength game_mem) = 3)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id875::int. (((0 <= row_id875) & (row_id875 < 3)) \<longrightarrow> (((((Zlength (Znth row_id875 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id875 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id876::int. (((0 <= col_id876) & (col_id876 < (Zlength (Znth row_id875 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id876 (Znth row_id875 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id876 (Znth row_id875 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id875 players ([] :: int list) :: (int list))) (Znth row_id875 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id877::int. (((0 <= k_id877) & (k_id877 < (i + 1))) \<longrightarrow> ~(((Beats (Znth k_id877 players ([] :: int list) :: (int list)) (Znth ((k_id877 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id877 players ([] :: int list) :: (int list)) (Znth ((k_id877 + 2) % 3) players ([] :: int list) :: (int list)))))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i >= 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  EX result::(int list).
  \<lceil>(Spec (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)) result)\<rceil>\<^sub>p &&
  \<lceil>(63 = (Znth 0 result 0))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (i::int).
      ((i >= 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id881::int. (((0 <= row_id881) & (row_id881 < 3)) \<longrightarrow> (((((Zlength (Znth row_id881 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id881 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id882::int. (((0 <= col_id882) & (col_id882 < (Zlength (Znth row_id881 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id882 (Znth row_id881 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id882 (Znth row_id881 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id881 players ([] :: int list) :: (int list))) (Znth row_id881 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id883::int. (((0 <= k_id883) & (k_id883 < i)) \<longrightarrow> ~(((Beats (Znth k_id883 players ([] :: int list) :: (int list)) (Znth ((k_id883 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id883 players ([] :: int list) :: (int list)) (Znth ((k_id883 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX result::(int list).
  \<lceil>(Spec (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)) result)\<rceil>\<^sub>p &&
  \<lceil>(63 = (Znth 0 result 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int) (retval_2::int).
      ((i = 0) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  EX result::(int list).
  \<lceil>(Spec (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)) result)\<rceil>\<^sub>p &&
  \<lceil>(70 = (Znth 0 result 0))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (i::int) (retval::int) (retval_2::int).
      ((i = 0) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id887::int. (((0 <= row_id887) & (row_id887 < 3)) \<longrightarrow> (((((Zlength (Znth row_id887 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id887 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id888::int. (((0 <= col_id888) & (col_id888 < (Zlength (Znth row_id887 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id888 (Znth row_id887 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id888 (Znth row_id887 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id887 players ([] :: int list) :: (int list))) (Znth row_id887 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id889::int. (((0 <= k_id889) & (k_id889 < i)) \<longrightarrow> ~(((Beats (Znth k_id889 players ([] :: int list) :: (int list)) (Znth ((k_id889 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id889 players ([] :: int list) :: (int list)) (Znth ((k_id889 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX result::(int list).
  \<lceil>(Spec (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)) result)\<rceil>\<^sub>p &&
  \<lceil>(70 = (Znth 0 result 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int) (retval_2::int).
      ((i = 1) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  EX result::(int list).
  \<lceil>(Spec (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)) result)\<rceil>\<^sub>p &&
  \<lceil>(77 = (Znth 0 result 0))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (i::int) (retval::int) (retval_2::int).
      ((i = 1) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id893::int. (((0 <= row_id893) & (row_id893 < 3)) \<longrightarrow> (((((Zlength (Znth row_id893 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id893 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id894::int. (((0 <= col_id894) & (col_id894 < (Zlength (Znth row_id893 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id894 (Znth row_id893 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id894 (Znth row_id893 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id893 players ([] :: int list) :: (int list))) (Znth row_id893 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id895::int. (((0 <= k_id895) & (k_id895 < i)) \<longrightarrow> ~(((Beats (Znth k_id895 players ([] :: int list) :: (int list)) (Znth ((k_id895 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id895 players ([] :: int list) :: (int list)) (Znth ((k_id895 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX result::(int list).
  \<lceil>(Spec (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)) result)\<rceil>\<^sub>p &&
  \<lceil>(77 = (Znth 0 result 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_4 :: "bool" where
  "solver_return_wit_4 \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int) (retval_2::int).
      ((i ~= 1) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  EX result::(int list).
  \<lceil>(Spec (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)) result)\<rceil>\<^sub>p &&
  \<lceil>(83 = (Znth 0 result 0))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (i::int) (retval::int) (retval_2::int).
      ((i ~= 1) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (0 <= retval_2) \<longrightarrow>
      (retval_2 <= 1) \<longrightarrow>
      ((retval_2 ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval_2 = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 2) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id899::int. (((0 <= row_id899) & (row_id899 < 3)) \<longrightarrow> (((((Zlength (Znth row_id899 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id899 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id900::int. (((0 <= col_id900) & (col_id900 < (Zlength (Znth row_id899 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id900 (Znth row_id899 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id900 (Znth row_id899 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id899 players ([] :: int list) :: (int list))) (Znth row_id899 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id901::int. (((0 <= k_id901) & (k_id901 < i)) \<longrightarrow> ~(((Beats (Znth k_id901 players ([] :: int list) :: (int list)) (Znth ((k_id901 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id901 players ([] :: int list) :: (int list)) (Znth ((k_id901 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX result::(int list).
  \<lceil>(Spec (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)) result)\<rceil>\<^sub>p &&
  \<lceil>(83 = (Znth 0 result 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_partial_solve_wit_1_pure :: "bool" where
  "solver_partial_solve_wit_1_pure \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(\<forall> row_id905::int. (((0 <= row_id905) & (row_id905 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id905 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id905 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id905 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id906::int. (((0 <= col_id906) & (col_id906 < (Zlength (Znth row_id905 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id906 (Znth row_id905 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id906 (Znth row_id905 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id905 players ([] :: int list) :: (int list))) (Znth row_id905 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(i ~= ((i + 1) % 3))\<rceil>\<^sub>p &&
  \<lceil>(((i + 1) % 3) < 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i + 1) % 3))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id907::int. (((0 <= row_id907) & (row_id907 < 3)) \<longrightarrow> (((((Zlength (Znth row_id907 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id907 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id908::int. (((0 <= col_id908) & (col_id908 < (Zlength (Znth row_id907 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id908 (Znth row_id907 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id908 (Znth row_id907 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id907 players ([] :: int list) :: (int list))) (Znth row_id907 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id909::int. (((0 <= k_id909) & (k_id909 < i)) \<longrightarrow> ~(((Beats (Znth k_id909 players ([] :: int list) :: (int list)) (Znth ((k_id909 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id909 players ([] :: int list) :: (int list)) (Znth ((k_id909 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(0 <= ((i + 1) % 3))\<rceil>\<^sub>p &&
  \<lceil>(((i + 1) % 3) < 3)\<rceil>\<^sub>p &&
  \<lceil>(i ~= ((i + 1) % 3))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id910::int. (((0 <= row_id910) & (row_id910 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id910 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id910 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id910 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id911::int. (((0 <= col_id911) & (col_id911 < (Zlength (Znth row_id910 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id911 (Znth row_id910 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id911 (Znth row_id910 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id910 players ([] :: int list) :: (int list))) (Znth row_id910 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p)))))"

abbreviation solver_partial_solve_wit_1_pure_split_goal_1 :: "bool" where
  "solver_partial_solve_wit_1_pure_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(0 <= ((i + 1) % 3))\<rceil>\<^sub>p))))"

abbreviation solver_partial_solve_wit_1_pure_split_goal_2 :: "bool" where
  "solver_partial_solve_wit_1_pure_split_goal_2 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(((i + 1) % 3) < 3)\<rceil>\<^sub>p))))"

abbreviation solver_partial_solve_wit_1_pure_split_goal_3 :: "bool" where
  "solver_partial_solve_wit_1_pure_split_goal_3 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(i ~= ((i + 1) % 3))\<rceil>\<^sub>p))))"

abbreviation solver_partial_solve_wit_1_pure_split_goal_4 :: "bool" where
  "solver_partial_solve_wit_1_pure_split_goal_4 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(\<forall> row_id924::int. (((0 <= row_id924) & (row_id924 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id924 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id924 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id924 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id925::int. (((0 <= col_id925) & (col_id925 < (Zlength (Znth row_id924 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id925 (Znth row_id924 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id925 (Znth row_id924 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id924 players ([] :: int list) :: (int list))) (Znth row_id924 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p))))"

abbreviation solver_partial_solve_wit_1_aux :: "bool" where
  "solver_partial_solve_wit_1_aux \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int).
      ((i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i + 1) % 3))\<rceil>\<^sub>p &&
  \<lceil>(((i + 1) % 3) < 3)\<rceil>\<^sub>p &&
  \<lceil>(i ~= ((i + 1) % 3))\<rceil>\<^sub>p &&
  \<lceil>((Zlength players) = 3)\<rceil>\<^sub>p &&
  \<lceil>(Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength game_mem) = 3)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id929::int. (((0 <= row_id929) & (row_id929 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id929 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id929 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id929 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id930::int. (((0 <= col_id930) & (col_id930 < (Zlength (Znth row_id929 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id930 (Znth row_id929 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id930 (Znth row_id929 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id929 players ([] :: int list) :: (int list))) (Znth row_id929 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(i < 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= 3)\<rceil>\<^sub>p &&
  \<lceil>((Zlength players) = 3)\<rceil>\<^sub>p &&
  \<lceil>(Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength game_mem) = 3)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id931::int. (((0 <= row_id931) & (row_id931 < 3)) \<longrightarrow> (((((Zlength (Znth row_id931 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id931 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id932::int. (((0 <= col_id932) & (col_id932 < (Zlength (Znth row_id931 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id932 (Znth row_id931 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id932 (Znth row_id931 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id931 players ([] :: int list) :: (int list))) (Znth row_id931 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id933::int. (((0 <= k_id933) & (k_id933 < i)) \<longrightarrow> ~(((Beats (Znth k_id933 players ([] :: int list) :: (int list)) (Znth ((k_id933 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id933 players ([] :: int list) :: (int list)) (Znth ((k_id933 + 2) % 3) players ([] :: int list) :: (int list)))))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (solver_partial_solve_wit_1_pure) \<longrightarrow> (solver_partial_solve_wit_1_aux)"

abbreviation solver_partial_solve_wit_2_pure :: "bool" where
  "solver_partial_solve_wit_2_pure \<equiv>
    (
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(\<forall> row_id937::int. (((0 <= row_id937) & (row_id937 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id937 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id937 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id937 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id938::int. (((0 <= col_id938) & (col_id938 < (Zlength (Znth row_id937 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id938 (Znth row_id937 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id938 (Znth row_id937 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id937 players ([] :: int list) :: (int list))) (Znth row_id937 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(i ~= ((i + 2) % 3))\<rceil>\<^sub>p &&
  \<lceil>(((i + 2) % 3) < 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i + 2) % 3))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((i <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row_id939::int. (((0 <= row_id939) & (row_id939 < 3)) \<longrightarrow> (((((Zlength (Znth row_id939 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id939 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id940::int. (((0 <= col_id940) & (col_id940 < (Zlength (Znth row_id939 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id940 (Znth row_id939 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id940 (Znth row_id939 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id939 players ([] :: int list) :: (int list))) (Znth row_id939 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id941::int. (((0 <= k_id941) & (k_id941 < i)) \<longrightarrow> ~(((Beats (Znth k_id941 players ([] :: int list) :: (int list)) (Znth ((k_id941 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id941 players ([] :: int list) :: (int list)) (Znth ((k_id941 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(0 <= ((i + 2) % 3))\<rceil>\<^sub>p &&
  \<lceil>(((i + 2) % 3) < 3)\<rceil>\<^sub>p &&
  \<lceil>(i ~= ((i + 2) % 3))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id942::int. (((0 <= row_id942) & (row_id942 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id942 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id942 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id942 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id943::int. (((0 <= col_id943) & (col_id943 < (Zlength (Znth row_id942 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id943 (Znth row_id942 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id943 (Znth row_id942 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id942 players ([] :: int list) :: (int list))) (Znth row_id942 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p)))))"

abbreviation solver_partial_solve_wit_2_pure_split_goal_1 :: "bool" where
  "solver_partial_solve_wit_2_pure_split_goal_1 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((i <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(0 <= ((i + 2) % 3))\<rceil>\<^sub>p))))"

abbreviation solver_partial_solve_wit_2_pure_split_goal_2 :: "bool" where
  "solver_partial_solve_wit_2_pure_split_goal_2 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((i <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(((i + 2) % 3) < 3)\<rceil>\<^sub>p))))"

abbreviation solver_partial_solve_wit_2_pure_split_goal_3 :: "bool" where
  "solver_partial_solve_wit_2_pure_split_goal_3 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((i <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(i ~= ((i + 2) % 3))\<rceil>\<^sub>p))))"

abbreviation solver_partial_solve_wit_2_pure_split_goal_4 :: "bool" where
  "solver_partial_solve_wit_2_pure_split_goal_4 \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((i <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** ((cenv_variable_address qcp_selected_env ''g'') # PTR |-> g)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(\<forall> row_id956::int. (((0 <= row_id956) & (row_id956 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id956 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id956 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id956 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id957::int. (((0 <= col_id957) & (col_id957 < (Zlength (Znth row_id956 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id957 (Znth row_id956 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id957 (Znth row_id956 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id956 players ([] :: int list) :: (int list))) (Znth row_id956 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p))))"

abbreviation solver_partial_solve_wit_2_aux :: "bool" where
  "solver_partial_solve_wit_2_aux \<equiv>
    (\<forall> (players::((int list) list)) (game_mem::(((int option) list) list)) (g::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (0 <= retval) \<longrightarrow>
      (retval <= 1) \<longrightarrow>
      ((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))) \<longrightarrow>
      ((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))) \<longrightarrow>
      (i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      ((Zlength players) = 3) \<longrightarrow>
      (Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list))) \<longrightarrow>
      ((Zlength game_mem) = 3) \<longrightarrow>
      (\<forall> row::int. (((0 <= row) & (row < 3)) \<longrightarrow> (((((Zlength (Znth row players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col::int. (((0 <= col) & (col < (Zlength (Znth row players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col (Znth row players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row players ([] :: int list) :: (int list))) (Znth row game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ~(((Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k players ([] :: int list) :: (int list)) (Znth ((k + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i + 2) % 3))\<rceil>\<^sub>p &&
  \<lceil>(((i + 2) % 3) < 3)\<rceil>\<^sub>p &&
  \<lceil>(i ~= ((i + 2) % 3))\<rceil>\<^sub>p &&
  \<lceil>((Zlength players) = 3)\<rceil>\<^sub>p &&
  \<lceil>(Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength game_mem) = 3)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id961::int. (((0 <= row_id961) & (row_id961 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id961 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id961 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id961 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id962::int. (((0 <= col_id962) & (col_id962 < (Zlength (Znth row_id961 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id962 (Znth row_id961 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id962 (Znth row_id961 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id961 players ([] :: int list) :: (int list))) (Znth row_id961 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(retval ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= retval)\<rceil>\<^sub>p &&
  \<lceil>(retval <= 1)\<rceil>\<^sub>p &&
  \<lceil>((retval ~= 0) \<longrightarrow> (Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>((retval = 0) \<longrightarrow> ~((Beats (Znth i players ([] :: int list) :: (int list)) (Znth ((i + 1) % 3) players ([] :: int list) :: (int list)))))\<rceil>\<^sub>p &&
  \<lceil>(i < 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= 3)\<rceil>\<^sub>p &&
  \<lceil>((Zlength players) = 3)\<rceil>\<^sub>p &&
  \<lceil>(Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength game_mem) = 3)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id963::int. (((0 <= row_id963) & (row_id963 < 3)) \<longrightarrow> (((((Zlength (Znth row_id963 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id963 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id964::int. (((0 <= col_id964) & (col_id964 < (Zlength (Znth row_id963 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id964 (Znth row_id963 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id964 (Znth row_id963 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id963 players ([] :: int list) :: (int list))) (Znth row_id963 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id965::int. (((0 <= k_id965) & (k_id965 < i)) \<longrightarrow> ~(((Beats (Znth k_id965 players ([] :: int list) :: (int list)) (Znth ((k_id965 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id965 players ([] :: int list) :: (int list)) (Znth ((k_id965 + 2) % 3) players ([] :: int list) :: (int list)))))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (solver_partial_solve_wit_2_pure) \<longrightarrow> (solver_partial_solve_wit_2_aux)"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec", "INT_MIN", "INT_MAX", "Beats", "Some", "None", "Pre", "Zlength", "Array2.replace_row", "CharArray.undef_full", "CharArray2.undef_missing_i", "IntArray.undef_full", "IntArray2.undef_missing_i", "CharArray.mixed_full", "Array2.replace_mixed_row", "IntArray.mixed_full", "CharArray2.undef_full", "CharArray.mixed_missing_i", "CharArray2.mixed_missing_i", "CharArray2.mixed_full", "IntArray2.undef_full", "Array2.some_rows", "Array2.mixed_def", "Array2.mixed_val", "IntArray.mixed_missing_i", "IntArray2.mixed_missing_i", "IntArray2.mixed_full", "CharArray.missing_i", "CharArray2.missing_i", "CharArray2.full", "replace_Znth", "IntArray.full", "Znth", "IntArray.missing_i", "IntArray2.missing_i", "IntArray2.full", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P010_48A_rock_paper_scissors_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct  + qcp_strategy_2: array2_strategy_goal.array2_Strategy_Correct  + qcp_strategy_3: array2_char_strategy_goal.array2_char_Strategy_Correct  + qcp_strategy_4: array2_ext_strategy_goal.array2_ext_Strategy_Correct 
+
  assumes proof_of_beats_safety_wit_1: "beats_safety_wit_1"
  and proof_of_beats_safety_wit_2: "beats_safety_wit_2"
  and proof_of_beats_safety_wit_3: "beats_safety_wit_3"
  and proof_of_beats_safety_wit_4: "beats_safety_wit_4"
  and proof_of_beats_safety_wit_5: "beats_safety_wit_5"
  and proof_of_beats_safety_wit_6: "beats_safety_wit_6"
  and proof_of_beats_safety_wit_7: "beats_safety_wit_7"
  and proof_of_beats_safety_wit_8: "beats_safety_wit_8"
  and proof_of_beats_safety_wit_9: "beats_safety_wit_9"
  and proof_of_beats_safety_wit_10: "beats_safety_wit_10"
  and proof_of_beats_safety_wit_11: "beats_safety_wit_11"
  and proof_of_beats_safety_wit_12: "beats_safety_wit_12"
  and proof_of_beats_safety_wit_13: "beats_safety_wit_13"
  and proof_of_beats_safety_wit_14: "beats_safety_wit_14"
  and proof_of_beats_return_wit_1: "beats_return_wit_1"
  and proof_of_beats_return_wit_2: "beats_return_wit_2"
  and proof_of_beats_return_wit_3: "beats_return_wit_3"
  and proof_of_beats_return_wit_4: "beats_return_wit_4"
  and proof_of_beats_return_wit_5: "beats_return_wit_5"
  and proof_of_beats_return_wit_6: "beats_return_wit_6"
  and proof_of_beats_return_wit_7: "beats_return_wit_7"
  and proof_of_beats_partial_solve_wit_1_pure: "beats_partial_solve_wit_1_pure"
  and proof_of_beats_partial_solve_wit_1: "beats_partial_solve_wit_1"
  and proof_of_beats_partial_solve_wit_2_pure: "beats_partial_solve_wit_2_pure"
  and proof_of_beats_partial_solve_wit_2: "beats_partial_solve_wit_2"
  and proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_safety_wit_5: "solver_safety_wit_5"
  and proof_of_solver_safety_wit_6: "solver_safety_wit_6"
  and proof_of_solver_safety_wit_7: "solver_safety_wit_7"
  and proof_of_solver_safety_wit_8: "solver_safety_wit_8"
  and proof_of_solver_safety_wit_9: "solver_safety_wit_9"
  and proof_of_solver_safety_wit_10: "solver_safety_wit_10"
  and proof_of_solver_safety_wit_11: "solver_safety_wit_11"
  and proof_of_solver_safety_wit_12: "solver_safety_wit_12"
  and proof_of_solver_safety_wit_13: "solver_safety_wit_13"
  and proof_of_solver_safety_wit_14: "solver_safety_wit_14"
  and proof_of_solver_safety_wit_15: "solver_safety_wit_15"
  and proof_of_solver_safety_wit_16: "solver_safety_wit_16"
  and proof_of_solver_safety_wit_17: "solver_safety_wit_17"
  and proof_of_solver_safety_wit_18: "solver_safety_wit_18"
  and proof_of_solver_safety_wit_19: "solver_safety_wit_19"
  and proof_of_solver_safety_wit_20: "solver_safety_wit_20"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_return_wit_4: "solver_return_wit_4"
  and proof_of_solver_partial_solve_wit_1_pure: "solver_partial_solve_wit_1_pure"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2_pure: "solver_partial_solve_wit_2_pure"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"

end
