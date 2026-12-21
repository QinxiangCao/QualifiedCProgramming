theory P011_765A_neverending_competitions_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_array2_ext.Array2_ExtLib" "P011_765A_neverending_competitions_lib" "Strategy_array2.array2_strategy_goal" "Strategy_array2_char.array2_char_strategy_goal" "Strategy_array2_ext.array2_ext_strategy_goal"
begin

named_theorems P011_765A_neverending_competitions_goal_vc_proofs "Primary VC proofs"

locale P011_765A_neverending_competitions_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (home_data::(int list)) (flights_data::(((int list) * (int list)) list)) (flight_rows::(((int option) list) list)) (home::int) (flights::int) (n::int) default__Prod__List_Z__List_Z.
      (((Zlength home_data) = 3) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < 3)) \<longrightarrow> ((65 <= (Znth j home_data 0)) & ((Znth j home_data 0) <= 90)))) \<longrightarrow>
      (1 <= (Zlength flights_data)) \<longrightarrow>
      ((Zlength flights_data) <= 100) \<longrightarrow>
      (Pre home_data flights_data) \<longrightarrow>
      (n = (Zlength flights_data)) \<longrightarrow>
      ((Zlength flight_rows) = n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id476::int. (((0 <= j_id476) & (j_id476 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id476 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id476 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id476 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id476 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id476 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id476 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id476) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id476 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''home'') # PTR |-> home)
  ** ((cenv_variable_address qcp_selected_env ''flights'') # PTR |-> flights)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string home home_data)
  ** (CharArray2.mixed_full flights n (16::int) flight_rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (home_data::(int list)) (flights_data::(((int list) * (int list)) list)) (flight_rows::(((int option) list) list)) (home::int) (flights::int) (n::int) default__Prod__List_Z__List_Z.
      (((Zlength home_data) = 3) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < 3)) \<longrightarrow> ((65 <= (Znth j home_data 0)) & ((Znth j home_data 0) <= 90)))) \<longrightarrow>
      (1 <= (Zlength flights_data)) \<longrightarrow>
      ((Zlength flights_data) <= 100) \<longrightarrow>
      (Pre home_data flights_data) \<longrightarrow>
      (n = (Zlength flights_data)) \<longrightarrow>
      ((Zlength flight_rows) = n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id479::int. (((0 <= j_id479) & (j_id479 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id479 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id479 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id479 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id479 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id479 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id479 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id479) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id479 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''home'') # PTR |-> home)
  ** ((cenv_variable_address qcp_selected_env ''flights'') # PTR |-> flights)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string home home_data)
  ** (CharArray2.mixed_full flights n (16::int) flight_rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (home_data::(int list)) (flights_data::(((int list) * (int list)) list)) (flight_rows::(((int option) list) list)) (home::int) (flights::int) (n::int) default__Prod__List_Z__List_Z.
      (((n AND 1) ~= 0) \<longrightarrow>
      ((Zlength home_data) = 3) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < 3)) \<longrightarrow> ((65 <= (Znth j home_data 0)) & ((Znth j home_data 0) <= 90)))) \<longrightarrow>
      (1 <= (Zlength flights_data)) \<longrightarrow>
      ((Zlength flights_data) <= 100) \<longrightarrow>
      (Pre home_data flights_data) \<longrightarrow>
      (n = (Zlength flights_data)) \<longrightarrow>
      ((Zlength flight_rows) = n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id482::int. (((0 <= j_id482) & (j_id482 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id482 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id482 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id482 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id482 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id482 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id482 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id482) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id482 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (store_string home home_data)
  ** (CharArray2.mixed_full flights n (16::int) flight_rows)) |-- (  EX result::(int list).
  \<lceil>(Spec home_data flights_data result)\<rceil>\<^sub>p &&
  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>(result = ((99::int) # ((111::int) # ((110::int) # ((116::int) # ((101::int) # ((115::int) # ((116::int) # ([] :: int list)))))))))\<rceil>\<^sub>p
  &&  (store_string home home_data)
  ** (CharArray2.mixed_full flights n (16::int) flight_rows)))))) \<or>
(
(\<forall> (home_data::(int list)) (flights_data::(((int list) * (int list)) list)) (flight_rows::(((int option) list) list)) (n::int) default__Prod__List_Z__List_Z.
      (((n AND 1) ~= 0) \<longrightarrow>
      ((Zlength home_data) = 3) \<longrightarrow>
      (\<forall> j_id483::int. (((0 <= j_id483) & (j_id483 < 3)) \<longrightarrow> ((65 <= (Znth j_id483 home_data 0)) & ((Znth j_id483 home_data 0) <= 90)))) \<longrightarrow>
      (1 <= (Zlength flights_data)) \<longrightarrow>
      ((Zlength flights_data) <= 100) \<longrightarrow>
      (Pre home_data flights_data) \<longrightarrow>
      (n = (Zlength flights_data)) \<longrightarrow>
      ((Zlength flight_rows) = n) \<longrightarrow>
      (\<forall> i_id484::int. (((0 <= i_id484) & (i_id484 < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i_id484 flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i_id484 flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i_id484 flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id485::int. (((0 <= j_id485) & (j_id485 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id485 (fst (Znth i_id484 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id485 (fst (Znth i_id484 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id485 (snd (Znth i_id484 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id485 (snd (Znth i_id484 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id485 (Znth i_id484 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id485 (fst (Znth i_id484 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id485) (Znth i_id484 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id485 (snd (Znth i_id484 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i_id484 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i_id484 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i_id484 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec home_data flights_data ((99::int) # ((111::int) # ((110::int) # ((116::int) # ((101::int) # ((115::int) # ((116::int) # ([] :: int list)))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (home_data::(int list)) (flights_data::(((int list) * (int list)) list)) (flight_rows::(((int option) list) list)) (n::int) default__Prod__List_Z__List_Z.
      (((n AND 1) ~= 0) \<longrightarrow>
      ((Zlength home_data) = 3) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < 3)) \<longrightarrow> ((65 <= (Znth j home_data 0)) & ((Znth j home_data 0) <= 90)))) \<longrightarrow>
      (1 <= (Zlength flights_data)) \<longrightarrow>
      ((Zlength flights_data) <= 100) \<longrightarrow>
      (Pre home_data flights_data) \<longrightarrow>
      (n = (Zlength flights_data)) \<longrightarrow>
      ((Zlength flight_rows) = n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id488::int. (((0 <= j_id488) & (j_id488 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id488 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id488 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id488 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id488 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id488 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id488 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id488) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id488 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (Spec home_data flights_data ((99::int) # ((111::int) # ((110::int) # ((116::int) # ((101::int) # ((115::int) # ((116::int) # ([] :: int list)))))))))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (home_data::(int list)) (flights_data::(((int list) * (int list)) list)) (flight_rows::(((int option) list) list)) (home::int) (flights::int) (n::int) default__Prod__List_Z__List_Z.
      (((n AND 1) = 0) \<longrightarrow>
      ((Zlength home_data) = 3) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < 3)) \<longrightarrow> ((65 <= (Znth j home_data 0)) & ((Znth j home_data 0) <= 90)))) \<longrightarrow>
      (1 <= (Zlength flights_data)) \<longrightarrow>
      ((Zlength flights_data) <= 100) \<longrightarrow>
      (Pre home_data flights_data) \<longrightarrow>
      (n = (Zlength flights_data)) \<longrightarrow>
      ((Zlength flight_rows) = n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id491::int. (((0 <= j_id491) & (j_id491 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id491 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id491 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id491 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id491 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id491 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id491 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id491) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id491 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (store_string home home_data)
  ** (CharArray2.mixed_full flights n (16::int) flight_rows)) |-- (  EX result::(int list).
  \<lceil>(Spec home_data flights_data result)\<rceil>\<^sub>p &&
  \<lceil>((1::int) = 1)\<rceil>\<^sub>p &&
  \<lceil>(result = ((104::int) # ((111::int) # ((109::int) # ((101::int) # ([] :: int list))))))\<rceil>\<^sub>p
  &&  (store_string home home_data)
  ** (CharArray2.mixed_full flights n (16::int) flight_rows)))))) \<or>
(
(\<forall> (home_data::(int list)) (flights_data::(((int list) * (int list)) list)) (flight_rows::(((int option) list) list)) (n::int) default__Prod__List_Z__List_Z.
      (((n AND 1) = 0) \<longrightarrow>
      ((Zlength home_data) = 3) \<longrightarrow>
      (\<forall> j_id492::int. (((0 <= j_id492) & (j_id492 < 3)) \<longrightarrow> ((65 <= (Znth j_id492 home_data 0)) & ((Znth j_id492 home_data 0) <= 90)))) \<longrightarrow>
      (1 <= (Zlength flights_data)) \<longrightarrow>
      ((Zlength flights_data) <= 100) \<longrightarrow>
      (Pre home_data flights_data) \<longrightarrow>
      (n = (Zlength flights_data)) \<longrightarrow>
      ((Zlength flight_rows) = n) \<longrightarrow>
      (\<forall> i_id493::int. (((0 <= i_id493) & (i_id493 < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i_id493 flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i_id493 flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i_id493 flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id494::int. (((0 <= j_id494) & (j_id494 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id494 (fst (Znth i_id493 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id494 (fst (Znth i_id493 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id494 (snd (Znth i_id493 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id494 (snd (Znth i_id493 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id494 (Znth i_id493 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id494 (fst (Znth i_id493 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id494) (Znth i_id493 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id494 (snd (Znth i_id493 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i_id493 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i_id493 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i_id493 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec home_data flights_data ((104::int) # ((111::int) # ((109::int) # ((101::int) # ([] :: int list))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (home_data::(int list)) (flights_data::(((int list) * (int list)) list)) (flight_rows::(((int option) list) list)) (n::int) default__Prod__List_Z__List_Z.
      (((n AND 1) = 0) \<longrightarrow>
      ((Zlength home_data) = 3) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < 3)) \<longrightarrow> ((65 <= (Znth j home_data 0)) & ((Znth j home_data 0) <= 90)))) \<longrightarrow>
      (1 <= (Zlength flights_data)) \<longrightarrow>
      ((Zlength flights_data) <= 100) \<longrightarrow>
      (Pre home_data flights_data) \<longrightarrow>
      (n = (Zlength flights_data)) \<longrightarrow>
      ((Zlength flight_rows) = n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id497::int. (((0 <= j_id497) & (j_id497 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id497 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id497 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id497 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id497 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id497 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id497 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id497) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id497 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (Spec home_data flights_data ((104::int) # ((111::int) # ((109::int) # ((101::int) # ([] :: int list))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec", "store_string", "Some", "None", "snd", "fst", "Pre", "Zlength", "Array2.replace_row", "CharArray.undef_full", "CharArray2.undef_missing_i", "IntArray.undef_full", "IntArray2.undef_missing_i", "CharArray.mixed_full", "Array2.replace_mixed_row", "IntArray.mixed_full", "CharArray2.undef_full", "CharArray.mixed_missing_i", "CharArray2.mixed_missing_i", "CharArray2.mixed_full", "IntArray2.undef_full", "Array2.some_rows", "Array2.mixed_def", "Array2.mixed_val", "IntArray.mixed_missing_i", "IntArray2.mixed_missing_i", "IntArray2.mixed_full", "CharArray.full", "CharArray.missing_i", "CharArray2.missing_i", "CharArray2.full", "replace_Znth", "IntArray.full", "Znth", "IntArray.missing_i", "IntArray2.missing_i", "IntArray2.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P011_765A_neverending_competitions_goal_Operations  + qcp_strategy_1: array2_strategy_goal.array2_Strategy_Correct  + qcp_strategy_2: array2_char_strategy_goal.array2_char_Strategy_Correct  + qcp_strategy_3: array2_ext_strategy_goal.array2_ext_Strategy_Correct 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"

end
