theory P011_765A_neverending_competitions_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_array2_ext.Array2_ExtLib" "P011_765A_neverending_competitions_lib" "Strategy_array2.array2_strategy_goal" "Strategy_array2_char.array2_char_strategy_goal" "Strategy_array2_ext.array2_ext_strategy_goal"
begin

named_theorems P011_765A_neverending_competitions_goal_vc_proofs "Primary VC proofs"

locale P011_765A_neverending_competitions_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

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
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id427::int. (((0 <= j_id427) & (j_id427 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id427 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id427 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id427 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id427 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id427 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id427 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id427) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id427 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (&(''home'') # PTR |-> home)
  ** (&(''flights'') # PTR |-> flights)
  ** (&(''n'') # INT |-> n)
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
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id430::int. (((0 <= j_id430) & (j_id430 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id430 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id430 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id430 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id430 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id430 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id430 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id430) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id430 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      ((  (&(''home'') # PTR |-> home)
  ** (&(''flights'') # PTR |-> flights)
  ** (&(''n'') # INT |-> n)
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
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id433::int. (((0 <= j_id433) & (j_id433 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id433 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id433 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id433 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id433 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id433 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id433 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id433) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id433 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      (\<forall> j_id434::int. (((0 <= j_id434) & (j_id434 < 3)) \<longrightarrow> ((65 <= (Znth j_id434 home_data 0)) & ((Znth j_id434 home_data 0) <= 90)))) \<longrightarrow>
      (1 <= (Zlength flights_data)) \<longrightarrow>
      ((Zlength flights_data) <= 100) \<longrightarrow>
      (Pre home_data flights_data) \<longrightarrow>
      (n = (Zlength flights_data)) \<longrightarrow>
      ((Zlength flight_rows) = n) \<longrightarrow>
      (\<forall> i_id435::int. (((0 <= i_id435) & (i_id435 < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i_id435 flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i_id435 flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i_id435 flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id436::int. (((0 <= j_id436) & (j_id436 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id436 (fst (Znth i_id435 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id436 (fst (Znth i_id435 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id436 (snd (Znth i_id435 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id436 (snd (Znth i_id435 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id436 (Znth i_id435 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id436 (fst (Znth i_id435 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id436) (Znth i_id435 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id436 (snd (Znth i_id435 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i_id435 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i_id435 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i_id435 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id439::int. (((0 <= j_id439) & (j_id439 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id439 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id439 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id439 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id439 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id439 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id439 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id439) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id439 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id442::int. (((0 <= j_id442) & (j_id442 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id442 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id442 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id442 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id442 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id442 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id442 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id442) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id442 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      (\<forall> j_id443::int. (((0 <= j_id443) & (j_id443 < 3)) \<longrightarrow> ((65 <= (Znth j_id443 home_data 0)) & ((Znth j_id443 home_data 0) <= 90)))) \<longrightarrow>
      (1 <= (Zlength flights_data)) \<longrightarrow>
      ((Zlength flights_data) <= 100) \<longrightarrow>
      (Pre home_data flights_data) \<longrightarrow>
      (n = (Zlength flights_data)) \<longrightarrow>
      ((Zlength flight_rows) = n) \<longrightarrow>
      (\<forall> i_id444::int. (((0 <= i_id444) & (i_id444 < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i_id444 flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i_id444 flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i_id444 flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id445::int. (((0 <= j_id445) & (j_id445 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id445 (fst (Znth i_id444 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id445 (fst (Znth i_id444 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id445 (snd (Znth i_id444 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id445 (snd (Znth i_id444 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id445 (Znth i_id444 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id445 (fst (Znth i_id444 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id445) (Znth i_id444 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id445 (snd (Znth i_id444 flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i_id444 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i_id444 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i_id444 flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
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
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((((((Zlength (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3) & ((Zlength (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list))) = 3)) & ((Zlength (Znth i flight_rows ([] :: (int option) list) :: ((int option) list))) = 16)) & (\<forall> j_id448::int. (((0 <= j_id448) & (j_id448 < 3)) \<longrightarrow> ((((((65 <= (Znth j_id448 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int)) & ((Znth j_id448 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & (65 <= (Znth j_id448 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int))) & ((Znth j_id448 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) <= 90)) & ((Znth j_id448 (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id448 (fst (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option)))) & ((Znth (5 + j_id448) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (Znth j_id448 (snd (Znth i flights_data default__Prod__List_Z__List_Z) :: (int list)) (0::int) :: int) :: (int option))))))) & ((Znth (3::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (45::int) :: (int option)))) & ((Znth (4::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (62::int) :: (int option)))) & ((Znth (8::int) (Znth i flight_rows ([] :: (int option) list) :: ((int option) list)) (None :: (int option)) :: (int option)) = (Some (0::int) :: (int option)))))) \<longrightarrow>
      (Spec home_data flights_data ((104::int) # ((111::int) # ((109::int) # ((101::int) # ([] :: int list))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec", "store_string", "Some", "None", "snd", "fst", "Pre", "Zlength", "Array2.replace_row", "CharArray.undef_full", "CharArray2.undef_missing_i", "IntArray.undef_full", "IntArray2.undef_missing_i", "CharArray.mixed_full", "Array2.replace_mixed_row", "IntArray.mixed_full", "CharArray2.undef_full", "CharArray.mixed_missing_i", "CharArray2.mixed_missing_i", "CharArray2.mixed_full", "IntArray2.undef_full", "Array2.some_rows", "Array2.mixed_def", "Array2.mixed_val", "IntArray.mixed_missing_i", "IntArray2.mixed_missing_i", "IntArray2.mixed_full", "CharArray.full", "CharArray.missing_i", "CharArray2.missing_i", "CharArray2.full", "replace_Znth", "IntArray.full", "Znth", "IntArray.missing_i", "IntArray2.missing_i", "IntArray2.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P011_765A_neverending_competitions_goal_Operations  + array2_strategy_goal.array2_Strategy_Correct  + array2_char_strategy_goal.array2_char_Strategy_Correct  + array2_ext_strategy_goal.array2_ext_Strategy_Correct 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"

end
