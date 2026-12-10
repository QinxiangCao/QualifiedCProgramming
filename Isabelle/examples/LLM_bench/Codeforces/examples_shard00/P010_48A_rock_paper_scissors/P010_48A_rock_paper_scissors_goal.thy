theory P010_48A_rock_paper_scissors_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "Strategy_array2_ext.Array2_ExtLib" "P010_48A_rock_paper_scissors_lib" "Strategy_string.string_strategy_goal" "Strategy_array2.array2_strategy_goal" "Strategy_array2_char.array2_char_strategy_goal" "Strategy_array2_ext.array2_ext_strategy_goal"
begin

named_theorems P010_48A_rock_paper_scissors_goal_vc_proofs "Primary VC proofs"

locale P010_48A_rock_paper_scissors_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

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
      ((  (undef_store_char &(''ac''))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)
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
      ((  (undef_store_char &(''bc''))
  ** (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(114 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(115 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(115 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(115 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(112 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(112 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(112 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(112 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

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
  ** (store_char &(''bc'') (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(114 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> row_id660::int. (((0 <= row_id660) & (row_id660 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id660 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id660 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id660 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id661::int. (((0 <= col_id661) & (col_id661 < (Zlength (Znth row_id660 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id661 (Znth row_id660 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id661 (Znth row_id660 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id660 players ([] :: int list) :: (int list))) (Znth row_id660 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      (\<forall> row_id668::int. (((0 <= row_id668) & (row_id668 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id668 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id668 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id668 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id669::int. (((0 <= col_id669) & (col_id669 < (Zlength (Znth row_id668 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id669 (Znth row_id668 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id669 (Znth row_id668 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id668 players ([] :: int list) :: (int list))) (Znth row_id668 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      (\<forall> row_id676::int. (((0 <= row_id676) & (row_id676 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id676 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id676 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id676 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id677::int. (((0 <= col_id677) & (col_id677 < (Zlength (Znth row_id676 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id677 (Znth row_id676 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id677 (Znth row_id676 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id676 players ([] :: int list) :: (int list))) (Znth row_id676 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      (\<forall> row_id684::int. (((0 <= row_id684) & (row_id684 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id684 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id684 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id684 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id685::int. (((0 <= col_id685) & (col_id685 < (Zlength (Znth row_id684 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id685 (Znth row_id684 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id685 (Znth row_id684 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id684 players ([] :: int list) :: (int list))) (Znth row_id684 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      (\<forall> row_id692::int. (((0 <= row_id692) & (row_id692 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id692 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id692 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id692 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id693::int. (((0 <= col_id693) & (col_id693 < (Zlength (Znth row_id692 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id693 (Znth row_id692 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id693 (Znth row_id692 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id692 players ([] :: int list) :: (int list))) (Znth row_id692 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      (\<forall> row_id700::int. (((0 <= row_id700) & (row_id700 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id700 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id700 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id700 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id701::int. (((0 <= col_id701) & (col_id701 < (Zlength (Znth row_id700 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id701 (Znth row_id700 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id701 (Znth row_id700 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id700 players ([] :: int list) :: (int list))) (Znth row_id700 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      (\<forall> row_id708::int. (((0 <= row_id708) & (row_id708 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id708 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id708 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id708 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id709::int. (((0 <= col_id709) & (col_id709 < (Zlength (Znth row_id708 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id709 (Znth row_id708 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id709 (Znth row_id708 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id708 players ([] :: int list) :: (int list))) (Znth row_id708 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      ((  (undef_store_char &(''ac''))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)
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
      (\<forall> row_id716::int. (((0 <= row_id716) & (row_id716 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id716 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id716 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id716 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id717::int. (((0 <= col_id717) & (col_id717 < (Zlength (Znth row_id716 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id717 (Znth row_id716 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id717 (Znth row_id716 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id716 players ([] :: int list) :: (int list))) (Znth row_id716 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (undef_store_char &(''ac''))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)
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
      ((  (undef_store_char &(''ac''))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)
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
  \<lceil>(\<forall> row_id722::int. (((0 <= row_id722) & (row_id722 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id722 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id722 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id722 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id723::int. (((0 <= col_id723) & (col_id723 < (Zlength (Znth row_id722 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id723 (Znth row_id722 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id723 (Znth row_id722 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id722 players ([] :: int list) :: (int list))) (Znth row_id722 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p
  &&  (store_char ((g + (ia * (sizeof(CHAR) * 16))) + (0 * sizeof(CHAR))) (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (CharArray.mixed_missing_i (g + (ia * (sizeof(CHAR) * 16))) (0::int) (0::int) (16::int) (Znth ia game_mem default__List__App_option_Z))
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
      ((  (undef_store_char &(''bc''))
  ** (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(Array2.mixed_def (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int))\<rceil>\<^sub>p))))) \<or>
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
      (\<forall> row_id726::int. (((0 <= row_id726) & (row_id726 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id726 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id726 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id726 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id727::int. (((0 <= col_id727) & (col_id727 < (Zlength (Znth row_id726 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id727 (Znth row_id726 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id727 (Znth row_id726 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id726 players ([] :: int list) :: (int list))) (Znth row_id726 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (undef_store_char &(''bc''))
  ** (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(Array2.mixed_def (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int))\<rceil>\<^sub>p)))))"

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
      ((  (undef_store_char &(''bc''))
  ** (CharArray2.mixed_full g (3::int) (16::int) (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)))
  ** (store_char &(''ac'') (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int))
  ** (&(''g'') # PTR |-> g)
  ** (&(''ia'') # INT |-> ia)
  ** (&(''ib'') # INT |-> ib)) |-- (  \<lceil>(Array2.mixed_def (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int))\<rceil>\<^sub>p))))"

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
  \<lceil>(\<forall> row_id732::int. (((0 <= row_id732) & (row_id732 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id732 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id732 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id732 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id733::int. (((0 <= col_id733) & (col_id733 < (Zlength (Znth row_id732 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id733 (Znth row_id732 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id733 (Znth row_id732 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id732 players ([] :: int list) :: (int list))) (Znth row_id732 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p
  &&  (store_char ((g + (ib * (sizeof(CHAR) * 16))) + (0 * sizeof(CHAR))) (Array2.mixed_val (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z) (0::int) :: int))
  ** (CharArray.mixed_missing_i (g + (ib * (sizeof(CHAR) * 16))) (0::int) (0::int) (16::int) (Znth ib (Array2.replace_mixed_row ia (replace_Znth (0::int) (Some (Array2.mixed_val (Znth ia game_mem default__List__App_option_Z) (0::int) :: int) :: (int option)) (Znth ia game_mem default__List__App_option_Z) :: ((int option) list)) game_mem :: (((int option) list) list)) default__List__App_option_Z))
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
      ((  (&(''i'') # INT |->_)
  ** (&(''g'') # PTR |-> g)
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
      ((  (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)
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
      ((  (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)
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
      ((  (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)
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
      ((  (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)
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
      ((  (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(((i + 2) ~= (INT_MIN)) | ((3::int) ~= (-1)))\<rceil>\<^sub>p &&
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>((i + 2) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(70 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(77 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(83 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (&(''g'') # PTR |-> g)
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id798::int. (((0 <= i_id798) & (i_id798 < 3)) \<longrightarrow> (((((Zlength (Znth i_id798 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth i_id798 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id799::int. (((0 <= j_id799) & (j_id799 < (Zlength (Znth i_id798 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth j_id799 (Znth i_id798 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id799 (Znth i_id798 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth i_id798 players ([] :: int list) :: (int list))) (Znth i_id798 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id800::int. (((0 <= k_id800) & (k_id800 < 0)) \<longrightarrow> ~(((Beats (Znth k_id800 players ([] :: int list) :: (int list)) (Znth ((k_id800 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id800 players ([] :: int list) :: (int list)) (Znth ((k_id800 + 2) % 3) players ([] :: int list) :: (int list)))))))\<rceil>\<^sub>p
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
  \<lceil>(\<forall> row_id807::int. (((0 <= row_id807) & (row_id807 < 3)) \<longrightarrow> (((((Zlength (Znth row_id807 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id807 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id808::int. (((0 <= col_id808) & (col_id808 < (Zlength (Znth row_id807 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id808 (Znth row_id807 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id808 (Znth row_id807 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id807 players ([] :: int list) :: (int list))) (Znth row_id807 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id809::int. (((0 <= k_id809) & (k_id809 < (i + 1))) \<longrightarrow> ~(((Beats (Znth k_id809 players ([] :: int list) :: (int list)) (Znth ((k_id809 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id809 players ([] :: int list) :: (int list)) (Znth ((k_id809 + 2) % 3) players ([] :: int list) :: (int list)))))))\<rceil>\<^sub>p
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
  \<lceil>(\<forall> row_id813::int. (((0 <= row_id813) & (row_id813 < 3)) \<longrightarrow> (((((Zlength (Znth row_id813 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id813 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id814::int. (((0 <= col_id814) & (col_id814 < (Zlength (Znth row_id813 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id814 (Znth row_id813 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id814 (Znth row_id813 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id813 players ([] :: int list) :: (int list))) (Znth row_id813 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id815::int. (((0 <= k_id815) & (k_id815 < (i + 1))) \<longrightarrow> ~(((Beats (Znth k_id815 players ([] :: int list) :: (int list)) (Znth ((k_id815 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id815 players ([] :: int list) :: (int list)) (Znth ((k_id815 + 2) % 3) players ([] :: int list) :: (int list)))))))\<rceil>\<^sub>p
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
      (\<forall> row_id819::int. (((0 <= row_id819) & (row_id819 < 3)) \<longrightarrow> (((((Zlength (Znth row_id819 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id819 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id820::int. (((0 <= col_id820) & (col_id820 < (Zlength (Znth row_id819 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id820 (Znth row_id819 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id820 (Znth row_id819 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id819 players ([] :: int list) :: (int list))) (Znth row_id819 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id821::int. (((0 <= k_id821) & (k_id821 < i)) \<longrightarrow> ~(((Beats (Znth k_id821 players ([] :: int list) :: (int list)) (Znth ((k_id821 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id821 players ([] :: int list) :: (int list)) (Znth ((k_id821 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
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
      (\<forall> row_id825::int. (((0 <= row_id825) & (row_id825 < 3)) \<longrightarrow> (((((Zlength (Znth row_id825 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id825 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id826::int. (((0 <= col_id826) & (col_id826 < (Zlength (Znth row_id825 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id826 (Znth row_id825 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id826 (Znth row_id825 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id825 players ([] :: int list) :: (int list))) (Znth row_id825 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id827::int. (((0 <= k_id827) & (k_id827 < i)) \<longrightarrow> ~(((Beats (Znth k_id827 players ([] :: int list) :: (int list)) (Znth ((k_id827 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id827 players ([] :: int list) :: (int list)) (Znth ((k_id827 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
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
      (\<forall> row_id831::int. (((0 <= row_id831) & (row_id831 < 3)) \<longrightarrow> (((((Zlength (Znth row_id831 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id831 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id832::int. (((0 <= col_id832) & (col_id832 < (Zlength (Znth row_id831 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id832 (Znth row_id831 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id832 (Znth row_id831 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id831 players ([] :: int list) :: (int list))) (Znth row_id831 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id833::int. (((0 <= k_id833) & (k_id833 < i)) \<longrightarrow> ~(((Beats (Znth k_id833 players ([] :: int list) :: (int list)) (Znth ((k_id833 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id833 players ([] :: int list) :: (int list)) (Znth ((k_id833 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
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
      (\<forall> row_id837::int. (((0 <= row_id837) & (row_id837 < 3)) \<longrightarrow> (((((Zlength (Znth row_id837 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id837 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id838::int. (((0 <= col_id838) & (col_id838 < (Zlength (Znth row_id837 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id838 (Znth row_id837 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id838 (Znth row_id837 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id837 players ([] :: int list) :: (int list))) (Znth row_id837 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id839::int. (((0 <= k_id839) & (k_id839 < i)) \<longrightarrow> ~(((Beats (Znth k_id839 players ([] :: int list) :: (int list)) (Znth ((k_id839 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id839 players ([] :: int list) :: (int list)) (Znth ((k_id839 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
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
      ((  (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(\<forall> row_id843::int. (((0 <= row_id843) & (row_id843 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id843 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id843 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id843 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id844::int. (((0 <= col_id844) & (col_id844 < (Zlength (Znth row_id843 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id844 (Znth row_id843 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id844 (Znth row_id843 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id843 players ([] :: int list) :: (int list))) (Znth row_id843 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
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
      (\<forall> row_id845::int. (((0 <= row_id845) & (row_id845 < 3)) \<longrightarrow> (((((Zlength (Znth row_id845 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id845 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id846::int. (((0 <= col_id846) & (col_id846 < (Zlength (Znth row_id845 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id846 (Znth row_id845 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id846 (Znth row_id845 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id845 players ([] :: int list) :: (int list))) (Znth row_id845 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id847::int. (((0 <= k_id847) & (k_id847 < i)) \<longrightarrow> ~(((Beats (Znth k_id847 players ([] :: int list) :: (int list)) (Znth ((k_id847 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id847 players ([] :: int list) :: (int list)) (Znth ((k_id847 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(0 <= ((i + 1) % 3))\<rceil>\<^sub>p &&
  \<lceil>(((i + 1) % 3) < 3)\<rceil>\<^sub>p &&
  \<lceil>(i ~= ((i + 1) % 3))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id848::int. (((0 <= row_id848) & (row_id848 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id848 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id848 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id848 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id849::int. (((0 <= col_id849) & (col_id849 < (Zlength (Znth row_id848 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id849 (Znth row_id848 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id849 (Znth row_id848 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id848 players ([] :: int list) :: (int list))) (Znth row_id848 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p)))))"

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
      ((  (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)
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
      ((  (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)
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
      ((  (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)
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
      ((  (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)
  ** (CharArray2.mixed_full g (3::int) (16::int) game_mem)) |-- (  \<lceil>(\<forall> row_id862::int. (((0 <= row_id862) & (row_id862 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id862 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id862 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id862 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id863::int. (((0 <= col_id863) & (col_id863 < (Zlength (Znth row_id862 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id863 (Znth row_id862 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id863 (Znth row_id862 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id862 players ([] :: int list) :: (int list))) (Znth row_id862 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p))))"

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
  \<lceil>(\<forall> row_id867::int. (((0 <= row_id867) & (row_id867 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id867 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id867 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id867 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id868::int. (((0 <= col_id868) & (col_id868 < (Zlength (Znth row_id867 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id868 (Znth row_id867 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id868 (Znth row_id867 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id867 players ([] :: int list) :: (int list))) (Znth row_id867 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(i < 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= 3)\<rceil>\<^sub>p &&
  \<lceil>((Zlength players) = 3)\<rceil>\<^sub>p &&
  \<lceil>(Pre (Znth (0::int) players ([] :: int list) :: (int list)) (Znth (1::int) players ([] :: int list) :: (int list)) (Znth (2::int) players ([] :: int list) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength game_mem) = 3)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id869::int. (((0 <= row_id869) & (row_id869 < 3)) \<longrightarrow> (((((Zlength (Znth row_id869 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id869 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id870::int. (((0 <= col_id870) & (col_id870 < (Zlength (Znth row_id869 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id870 (Znth row_id869 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id870 (Znth row_id869 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id869 players ([] :: int list) :: (int list))) (Znth row_id869 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id871::int. (((0 <= k_id871) & (k_id871 < i)) \<longrightarrow> ~(((Beats (Znth k_id871 players ([] :: int list) :: (int list)) (Znth ((k_id871 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id871 players ([] :: int list) :: (int list)) (Znth ((k_id871 + 2) % 3) players ([] :: int list) :: (int list)))))))\<rceil>\<^sub>p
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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(\<forall> row_id875::int. (((0 <= row_id875) & (row_id875 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id875 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id875 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id875 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id876::int. (((0 <= col_id876) & (col_id876 < (Zlength (Znth row_id875 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id876 (Znth row_id875 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id876 (Znth row_id875 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id875 players ([] :: int list) :: (int list))) (Znth row_id875 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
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
      (\<forall> row_id877::int. (((0 <= row_id877) & (row_id877 < 3)) \<longrightarrow> (((((Zlength (Znth row_id877 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id877 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id878::int. (((0 <= col_id878) & (col_id878 < (Zlength (Znth row_id877 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id878 (Znth row_id877 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id878 (Znth row_id877 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id877 players ([] :: int list) :: (int list))) (Znth row_id877 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (\<forall> k_id879::int. (((0 <= k_id879) & (k_id879 < i)) \<longrightarrow> ~(((Beats (Znth k_id879 players ([] :: int list) :: (int list)) (Znth ((k_id879 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id879 players ([] :: int list) :: (int list)) (Znth ((k_id879 + 2) % 3) players ([] :: int list) :: (int list))))))) \<longrightarrow>
      ((  (CharArray2.mixed_full g (3::int) (16::int) game_mem)
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(0 <= ((i + 2) % 3))\<rceil>\<^sub>p &&
  \<lceil>(((i + 2) % 3) < 3)\<rceil>\<^sub>p &&
  \<lceil>(i ~= ((i + 2) % 3))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> row_id880::int. (((0 <= row_id880) & (row_id880 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id880 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id880 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id880 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id881::int. (((0 <= col_id881) & (col_id881 < (Zlength (Znth row_id880 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id881 (Znth row_id880 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id881 (Znth row_id880 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id880 players ([] :: int list) :: (int list))) (Znth row_id880 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p)))))"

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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(0 <= ((i + 2) % 3))\<rceil>\<^sub>p))))"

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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(((i + 2) % 3) < 3)\<rceil>\<^sub>p))))"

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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(i ~= ((i + 2) % 3))\<rceil>\<^sub>p))))"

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
  ** (&(''g'') # PTR |-> g)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(\<forall> row_id894::int. (((0 <= row_id894) & (row_id894 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id894 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id894 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id894 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id895::int. (((0 <= col_id895) & (col_id895 < (Zlength (Znth row_id894 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id895 (Znth row_id894 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id895 (Znth row_id894 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id894 players ([] :: int list) :: (int list))) (Znth row_id894 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p))))"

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
  \<lceil>(\<forall> row_id899::int. (((0 <= row_id899) & (row_id899 < 3)) \<longrightarrow> (((((0 < (Zlength (Znth row_id899 players ([] :: int list) :: (int list)))) & ((Zlength (Znth row_id899 players ([] :: int list) :: (int list))) < 16)) & ((Zlength (Znth row_id899 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id900::int. (((0 <= col_id900) & (col_id900 < (Zlength (Znth row_id899 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id900 (Znth row_id899 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id900 (Znth row_id899 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id899 players ([] :: int list) :: (int list))) (Znth row_id899 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> row_id901::int. (((0 <= row_id901) & (row_id901 < 3)) \<longrightarrow> (((((Zlength (Znth row_id901 players ([] :: int list) :: (int list))) < 16) & ((Zlength (Znth row_id901 game_mem ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> col_id902::int. (((0 <= col_id902) & (col_id902 < (Zlength (Znth row_id901 players ([] :: int list) :: (int list))))) \<longrightarrow> ((Znth col_id902 (Znth row_id901 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth col_id902 (Znth row_id901 players ([] :: int list) :: (int list)) (0::int) :: int) :: (int option)))))) & ((Znth (Zlength (Znth row_id901 players ([] :: int list) :: (int list))) (Znth row_id901 game_mem ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id903::int. (((0 <= k_id903) & (k_id903 < i)) \<longrightarrow> ~(((Beats (Znth k_id903 players ([] :: int list) :: (int list)) (Znth ((k_id903 + 1) % 3) players ([] :: int list) :: (int list))) & (Beats (Znth k_id903 players ([] :: int list) :: (int list)) (Znth ((k_id903 + 2) % 3) players ([] :: int list) :: (int list)))))))\<rceil>\<^sub>p
  &&  (CharArray2.mixed_full g (3::int) (16::int) game_mem)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (solver_partial_solve_wit_2_pure) \<longrightarrow> (solver_partial_solve_wit_2_aux)"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec", "INT_MIN", "INT_MAX", "Beats", "Some", "None", "Pre", "Zlength", "Array2.replace_row", "CharArray.undef_full", "CharArray2.undef_missing_i", "IntArray.undef_full", "IntArray2.undef_missing_i", "CharArray.mixed_full", "Array2.replace_mixed_row", "IntArray.mixed_full", "CharArray2.undef_full", "CharArray.mixed_missing_i", "CharArray2.mixed_missing_i", "CharArray2.mixed_full", "IntArray2.undef_full", "Array2.some_rows", "Array2.mixed_def", "Array2.mixed_val", "IntArray.mixed_missing_i", "IntArray2.mixed_missing_i", "IntArray2.mixed_full", "CharArray.missing_i", "CharArray2.missing_i", "CharArray2.full", "replace_Znth", "IntArray.full", "Znth", "IntArray.missing_i", "IntArray2.missing_i", "IntArray2.full", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P010_48A_rock_paper_scissors_goal_Operations  + string_strategy_goal.string_Strategy_Correct  + array2_strategy_goal.array2_Strategy_Correct  + array2_char_strategy_goal.array2_char_Strategy_Correct  + array2_ext_strategy_goal.array2_ext_Strategy_Correct 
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
