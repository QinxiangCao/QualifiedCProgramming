theory CharPtrArray2D_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_ptr_array2.ptr_array2_strategy_goal"
begin

named_theorems CharPtrArray2D_goal_vc_proofs "Primary VC proofs"

locale CharPtrArray2D_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation check_dict_case_safety_wit_1 :: "bool" where
  "check_dict_case_safety_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id488::int. (\<forall> i::int. (((((0 <= k_id488) & (k_id488 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id488 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id488 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (&(''isupper'') # INT |->_)
  ** (&(''islower'') # INT |-> 0)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_2 :: "bool" where
  "check_dict_case_safety_wit_2 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id491::int. (\<forall> i::int. (((((0 <= k_id491) & (k_id491 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id491 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id491 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (&(''islower'') # INT |->_)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_3 :: "bool" where
  "check_dict_case_safety_wit_3 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id494::int. (\<forall> i::int. (((((0 <= k_id494) & (k_id494 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id494 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id494 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (&(''isupper'') # INT |-> 0)
  ** (&(''islower'') # INT |-> 0)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_4 :: "bool" where
  "check_dict_case_safety_wit_4 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((dict_size = 0) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id497::int. (\<forall> i::int. (((((0 <= k_id497) & (k_id497 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id497 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id497 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (&(''isupper'') # INT |-> 0)
  ** (&(''islower'') # INT |-> 0)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_5 :: "bool" where
  "check_dict_case_safety_wit_5 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((dict_size ~= 0) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id500::int. (\<forall> i::int. (((((0 <= k_id500) & (k_id500 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id500 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id500 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (&(''k'') # INT |->_)
  ** (&(''isupper'') # INT |-> 0)
  ** (&(''islower'') # INT |-> 0)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_6 :: "bool" where
  "check_dict_case_safety_wit_6 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id503::int. (\<forall> i::int. (((((0 <= r_id503) & (r_id503 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id503 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id503 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_7 :: "bool" where
  "check_dict_case_safety_wit_7 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      ((0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id506::int. (\<forall> i0::int. (((((0 <= r_id506) & (r_id506 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id506 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id506 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_8 :: "bool" where
  "check_dict_case_safety_wit_8 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id509::int. (\<forall> i0::int. (((((0 <= r_id509) & (r_id509 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id509 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id509 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(65 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 65)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_9 :: "bool" where
  "check_dict_case_safety_wit_9 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id512::int. (\<forall> i0::int. (((((0 <= r_id512) & (r_id512 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id512 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id512 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(90 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 90)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_10 :: "bool" where
  "check_dict_case_safety_wit_10 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id515::int. (\<forall> i0::int. (((((0 <= r_id515) & (r_id515 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id515 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id515 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(97 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 97)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_11 :: "bool" where
  "check_dict_case_safety_wit_11 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id518::int. (\<forall> i0::int. (((((0 <= r_id518) & (r_id518 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id518 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id518 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(122 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 122)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_12 :: "bool" where
  "check_dict_case_safety_wit_12 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id521::int. (\<forall> i0::int. (((((0 <= r_id521) & (r_id521 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id521 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id521 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(122 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 122)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_13 :: "bool" where
  "check_dict_case_safety_wit_13 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id524::int. (\<forall> i0::int. (((((0 <= r_id524) & (r_id524 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id524 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id524 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_14 :: "bool" where
  "check_dict_case_safety_wit_14 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id527::int. (\<forall> i0::int. (((((0 <= r_id527) & (r_id527 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id527 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id527 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_15 :: "bool" where
  "check_dict_case_safety_wit_15 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id530::int. (\<forall> i0::int. (((((0 <= r_id530) & (r_id530 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id530 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id530 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_16 :: "bool" where
  "check_dict_case_safety_wit_16 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id533::int. (\<forall> i0::int. (((((0 <= r_id533) & (r_id533 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id533 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id533 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_17 :: "bool" where
  "check_dict_case_safety_wit_17 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id536::int. (\<forall> i0::int. (((((0 <= r_id536) & (r_id536 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id536 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id536 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(65 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 65)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_18 :: "bool" where
  "check_dict_case_safety_wit_18 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id539::int. (\<forall> i0::int. (((((0 <= r_id539) & (r_id539 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id539 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id539 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(65 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 65)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_19 :: "bool" where
  "check_dict_case_safety_wit_19 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id542::int. (\<forall> i0::int. (((((0 <= r_id542) & (r_id542 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id542 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id542 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_20 :: "bool" where
  "check_dict_case_safety_wit_20 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id545::int. (\<forall> i0::int. (((((0 <= r_id545) & (r_id545 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id545 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id545 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_21 :: "bool" where
  "check_dict_case_safety_wit_21 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id548::int. (\<forall> i0::int. (((((0 <= r_id548) & (r_id548 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id548 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id548 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(90 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 90)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_22 :: "bool" where
  "check_dict_case_safety_wit_22 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id551::int. (\<forall> i0::int. (((((0 <= r_id551) & (r_id551 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id551 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id551 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(90 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 90)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_23 :: "bool" where
  "check_dict_case_safety_wit_23 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id554::int. (\<forall> i0::int. (((((0 <= r_id554) & (r_id554 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id554 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id554 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_24 :: "bool" where
  "check_dict_case_safety_wit_24 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id557::int. (\<forall> i0::int. (((((0 <= r_id557) & (r_id557 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id557 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id557 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_25 :: "bool" where
  "check_dict_case_safety_wit_25 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id560::int. (\<forall> i0::int. (((((0 <= r_id560) & (r_id560 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id560 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id560 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_26 :: "bool" where
  "check_dict_case_safety_wit_26 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id563::int. (\<forall> i0::int. (((((0 <= r_id563) & (r_id563 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id563 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id563 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(97 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 97)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_27 :: "bool" where
  "check_dict_case_safety_wit_27 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id566::int. (\<forall> i0::int. (((((0 <= r_id566) & (r_id566 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id566 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id566 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(97 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 97)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_28 :: "bool" where
  "check_dict_case_safety_wit_28 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id569::int. (\<forall> i0::int. (((((0 <= r_id569) & (r_id569 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id569 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id569 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_29 :: "bool" where
  "check_dict_case_safety_wit_29 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id572::int. (\<forall> i0::int. (((((0 <= r_id572) & (r_id572 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id572 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id572 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_30 :: "bool" where
  "check_dict_case_safety_wit_30 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id575::int. (\<forall> i0::int. (((((0 <= r_id575) & (r_id575 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id575 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id575 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(122 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 122)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_31 :: "bool" where
  "check_dict_case_safety_wit_31 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id578::int. (\<forall> i0::int. (((((0 <= r_id578) & (r_id578 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id578 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id578 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_32 :: "bool" where
  "check_dict_case_safety_wit_32 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id581::int. (\<forall> i0::int. (((((0 <= r_id581) & (r_id581 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id581 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id581 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_33 :: "bool" where
  "check_dict_case_safety_wit_33 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id584::int. (\<forall> i0::int. (((((0 <= r_id584) & (r_id584 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id584 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id584 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((1 + islower) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (1 + islower))\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_34 :: "bool" where
  "check_dict_case_safety_wit_34 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id587::int. (\<forall> i0::int. (((((0 <= r_id587) & (r_id587 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id587 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id587 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> 1)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((isupper + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (isupper + 1))\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_35 :: "bool" where
  "check_dict_case_safety_wit_35 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id590::int. (\<forall> i0::int. (((((0 <= r_id590) & (r_id590 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id590 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id590 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> 1)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_36 :: "bool" where
  "check_dict_case_safety_wit_36 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id593::int. (\<forall> i0::int. (((((0 <= r_id593) & (r_id593 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id593 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id593 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_37 :: "bool" where
  "check_dict_case_safety_wit_37 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id596::int. (\<forall> i0::int. (((((0 <= r_id596) & (r_id596 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id596 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id596 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> 1)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_38 :: "bool" where
  "check_dict_case_safety_wit_38 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id599::int. (\<forall> i0::int. (((((0 <= r_id599) & (r_id599 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id599 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id599 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_39 :: "bool" where
  "check_dict_case_safety_wit_39 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id602::int. (\<forall> i0::int. (((((0 <= r_id602) & (r_id602 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id602 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id602 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> 1)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id604::int. (((0 <= r_id604) & (r_id604 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id604 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id604 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id604 rows ([] :: int list) :: (int list))) - 1) (Znth r_id604 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id605::int. (\<forall> i0_id606::int. (((((0 <= r_id605) & (r_id605 < dict_size)) & (0 <= i0_id606)) & (i0_id606 < ((Zlength (Znth r_id605 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id606 (Znth r_id605 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> 1)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p)))))"

abbreviation check_dict_case_safety_wit_39_split_goal_1 :: "bool" where
  "check_dict_case_safety_wit_39_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id608::int. (\<forall> i0::int. (((((0 <= r_id608) & (r_id608 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id608 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id608 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> 1)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_39_split_goal_2 :: "bool" where
  "check_dict_case_safety_wit_39_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id611::int. (\<forall> i0::int. (((((0 <= r_id611) & (r_id611 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id611 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id611 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> 1)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_40 :: "bool" where
  "check_dict_case_safety_wit_40 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id614::int. (\<forall> i0::int. (((((0 <= r_id614) & (r_id614 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id614 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id614 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> 1)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_41 :: "bool" where
  "check_dict_case_safety_wit_41 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id617::int. (\<forall> i0::int. (((((0 <= r_id617) & (r_id617 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id617 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id617 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id619::int. (((0 <= r_id619) & (r_id619 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id619 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id619 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id619 rows ([] :: int list) :: (int list))) - 1) (Znth r_id619 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id620::int. (\<forall> i0_id621::int. (((((0 <= r_id620) & (r_id620 < dict_size)) & (0 <= i0_id621)) & (i0_id621 < ((Zlength (Znth r_id620 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id621 (Znth r_id620 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p)))))"

abbreviation check_dict_case_safety_wit_41_split_goal_1 :: "bool" where
  "check_dict_case_safety_wit_41_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id623::int. (\<forall> i0::int. (((((0 <= r_id623) & (r_id623 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id623 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id623 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_41_split_goal_2 :: "bool" where
  "check_dict_case_safety_wit_41_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id626::int. (\<forall> i0::int. (((((0 <= r_id626) & (r_id626 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id626 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id626 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_42 :: "bool" where
  "check_dict_case_safety_wit_42 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id629::int. (\<forall> i0::int. (((((0 <= r_id629) & (r_id629 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id629 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id629 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (&(''i'') # INT |-> i)
  ** (&(''k'') # INT |-> k)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''key'') # PTR |-> row_ptr)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_43 :: "bool" where
  "check_dict_case_safety_wit_43 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id632::int. (\<forall> i0::int. (((((0 <= r_id632) & (r_id632 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id632 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id632 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (&(''k'') # INT |-> k)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_44 :: "bool" where
  "check_dict_case_safety_wit_44 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id635::int. (\<forall> i0::int. (((((0 <= r_id635) & (r_id635 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id635 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id635 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (&(''k'') # INT |-> k)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_45 :: "bool" where
  "check_dict_case_safety_wit_45 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((k >= dict_size) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id638::int. (\<forall> i::int. (((((0 <= r_id638) & (r_id638 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id638 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id638 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (&(''dict_size'') # INT |-> dict_size)
  ** (&(''keys'') # PTR |-> keys)
  ** (&(''islower'') # INT |-> islower)
  ** (&(''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_entail_wit_1 :: "bool" where
  "check_dict_case_entail_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((dict_size ~= 0) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id641::int. (\<forall> i::int. (((((0 <= k_id641) & (k_id641 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id641 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id641 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id644::int. (\<forall> i_id645::int. (((((0 <= r_id644) & (r_id644 < dict_size)) & (0 <= i_id645)) & (i_id645 < ((Zlength (Znth r_id644 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_id645 (Znth r_id644 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_entail_wit_2 :: "bool" where
  "check_dict_case_entail_wit_2 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((k < dict_size) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id648::int. (\<forall> i::int. (((((0 <= r_id648) & (r_id648 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id648 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id648 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.full keys dict_size rows)) |-- (  EX row_ptr::int.
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id650::int. (((0 <= r_id650) & (r_id650 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id650 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id650 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id650 rows ([] :: int list) :: (int list))) - 1) (Znth r_id650 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id651::int. (\<forall> i_id652::int. (((((0 <= r_id651) & (r_id651 < dict_size)) & (0 <= i_id652)) & (i_id652 < ((Zlength (Znth r_id651 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_id652 (Znth r_id651 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size::int) (k::int) (islower::int) (isupper::int) (row_ptr_id646::int) default__List_Z.
      ((k < dict_size) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id653::int. (((0 <= r_id653) & (r_id653 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id653 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id653 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id653 rows ([] :: int list) :: (int list))) - 1) (Znth r_id653 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id654::int. (\<forall> i_id655::int. (((((0 <= r_id654) & (r_id654 < dict_size)) & (0 <= i_id655)) & (i_id655 < ((Zlength (Znth r_id654 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_id655 (Znth r_id654 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr_id646 (Zlength (Znth k rows default__List_Z)) (Znth k rows default__List_Z))) |-- (  (CharArray.full row_ptr_id646 (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list))))))))"

abbreviation check_dict_case_entail_wit_2_split_goal_spatial :: "bool" where
  "check_dict_case_entail_wit_2_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (dict_size::int) (k::int) (islower::int) (isupper::int) (row_ptr::int) default__List_Z.
      ((k < dict_size) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id657::int. (\<forall> i::int. (((((0 <= r_id657) & (r_id657 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id657 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id657 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows default__List_Z)) (Znth k rows default__List_Z))) |-- (  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))"

abbreviation check_dict_case_entail_wit_3 :: "bool" where
  "check_dict_case_entail_wit_3 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id660::int. (\<forall> i::int. (((((0 <= r_id660) & (r_id660 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id660 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id660 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id662::int. (((0 <= r_id662) & (r_id662 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id662 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id662 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id662 rows ([] :: int list) :: (int list))) - 1) (Znth r_id662 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id663::int. (\<forall> i_id664::int. (((((0 <= r_id663) & (r_id663 < dict_size)) & (0 <= i_id664)) & (i_id664 < ((Zlength (Znth r_id663 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_id664 (Znth r_id663 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))"

abbreviation check_dict_case_entail_wit_4 :: "bool" where
  "check_dict_case_entail_wit_4 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id666::int. (\<forall> i::int. (((((0 <= r_id666) & (r_id666 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id666 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id666 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id668::int. (((0 <= r_id668) & (r_id668 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id668 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id668 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id668 rows ([] :: int list) :: (int list))) - 1) (Znth r_id668 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id669::int. (\<forall> i0::int. (((((0 <= r_id669) & (r_id669 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id669 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id669 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id671::int. (((0 <= r_id671) & (r_id671 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id671 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id671 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id671 rows ([] :: int list) :: (int list))) - 1) (Znth r_id671 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id672::int. (\<forall> i_id673::int. (((((0 <= r_id672) & (r_id672 < dict_size)) & (0 <= i_id673)) & (i_id673 < ((Zlength (Znth r_id672 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_id673 (Znth r_id672 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation check_dict_case_entail_wit_4_split_goal_1 :: "bool" where
  "check_dict_case_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id675::int. (\<forall> i::int. (((((0 <= r_id675) & (r_id675 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id675 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id675 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 < (Zlength (Znth k rows ([] :: int list) :: (int list))))))"

abbreviation check_dict_case_entail_wit_5_1 :: "bool" where
  "check_dict_case_entail_wit_5_1 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id678::int. (\<forall> i0::int. (((((0 <= r_id678) & (r_id678 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id678 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id678 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id680::int. (((0 <= r_id680) & (r_id680 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id680 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id680 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id680 rows ([] :: int list) :: (int list))) - 1) (Znth r_id680 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id681::int. (\<forall> i0_id682::int. (((((0 <= r_id681) & (r_id681 < dict_size)) & (0 <= i0_id682)) & (i0_id682 < ((Zlength (Znth r_id681 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id682 (Znth r_id681 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id683::int. (((0 <= r_id683) & (r_id683 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id683 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id683 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id683 rows ([] :: int list) :: (int list))) - 1) (Znth r_id683 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id684::int. (\<forall> i0_id685::int. (((((0 <= r_id684) & (r_id684 < dict_size)) & (0 <= i0_id685)) & (i0_id685 < ((Zlength (Znth r_id684 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id685 (Znth r_id684 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation check_dict_case_entail_wit_5_1_split_goal_1 :: "bool" where
  "check_dict_case_entail_wit_5_1_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (dict_size::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id687::int. (\<forall> i0::int. (((((0 <= r_id687) & (r_id687 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id687 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id687 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))))"

abbreviation check_dict_case_entail_wit_5_2 :: "bool" where
  "check_dict_case_entail_wit_5_2 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id690::int. (\<forall> i0::int. (((((0 <= r_id690) & (r_id690 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id690 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id690 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id692::int. (((0 <= r_id692) & (r_id692 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id692 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id692 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id692 rows ([] :: int list) :: (int list))) - 1) (Znth r_id692 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id693::int. (\<forall> i0_id694::int. (((((0 <= r_id693) & (r_id693 < dict_size)) & (0 <= i0_id694)) & (i0_id694 < ((Zlength (Znth r_id693 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id694 (Znth r_id693 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id695::int. (((0 <= r_id695) & (r_id695 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id695 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id695 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id695 rows ([] :: int list) :: (int list))) - 1) (Znth r_id695 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id696::int. (\<forall> i0_id697::int. (((((0 <= r_id696) & (r_id696 < dict_size)) & (0 <= i0_id697)) & (i0_id697 < ((Zlength (Znth r_id696 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id697 (Znth r_id696 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation check_dict_case_entail_wit_5_2_split_goal_1 :: "bool" where
  "check_dict_case_entail_wit_5_2_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (dict_size::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id699::int. (\<forall> i0::int. (((((0 <= r_id699) & (r_id699 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id699 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id699 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))))"

abbreviation check_dict_case_entail_wit_6 :: "bool" where
  "check_dict_case_entail_wit_6 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id702::int. (\<forall> i0::int. (((((0 <= r_id702) & (r_id702 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id702 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id702 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id704::int. (((0 <= r_id704) & (r_id704 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id704 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id704 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id704 rows ([] :: int list) :: (int list))) - 1) (Znth r_id704 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id705::int. (\<forall> i0_id706::int. (((((0 <= r_id705) & (r_id705 < dict_size)) & (0 <= i0_id706)) & (i0_id706 < ((Zlength (Znth r_id705 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id706 (Znth r_id705 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p
  &&  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id707::int. (((0 <= r_id707) & (r_id707 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id707 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id707 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id707 rows ([] :: int list) :: (int list))) - 1) (Znth r_id707 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id708::int. (\<forall> i0_id709::int. (((((0 <= r_id708) & (r_id708 < dict_size)) & (0 <= i0_id709)) & (i0_id709 < ((Zlength (Znth r_id708 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id709 (Znth r_id708 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_entail_wit_6_split_goal_spatial :: "bool" where
  "check_dict_case_entail_wit_6_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id711::int. (\<forall> i0::int. (((((0 <= r_id711) & (r_id711 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id711 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id711 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_entail_wit_7 :: "bool" where
  "check_dict_case_entail_wit_7 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id714::int. (\<forall> i0::int. (((((0 <= r_id714) & (r_id714 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id714 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id714 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= (k + 1))\<rceil>\<^sub>p &&
  \<lceil>((k + 1) <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id716::int. (((0 <= r_id716) & (r_id716 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id716 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id716 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id716 rows ([] :: int list) :: (int list))) - 1) (Znth r_id716 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id717::int. (\<forall> i::int. (((((0 <= r_id717) & (r_id717 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id717 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id717 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_1 :: "bool" where
  "check_dict_case_return_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((k >= dict_size) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id720::int. (\<forall> i::int. (((((0 <= r_id720) & (r_id720 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id720 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id720 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.full keys dict_size rows)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_2 :: "bool" where
  "check_dict_case_return_wit_2 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id723::int. (\<forall> i0::int. (((((0 <= r_id723) & (r_id723 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id723 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id723 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id725::int. (((0 <= r_id725) & (r_id725 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id725 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id725 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id725 rows ([] :: int list) :: (int list))) - 1) (Znth r_id725 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id726::int. (\<forall> i0_id727::int. (((((0 <= r_id726) & (r_id726 < dict_size)) & (0 <= i0_id727)) & (i0_id727 < ((Zlength (Znth r_id726 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id727 (Znth r_id726 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_return_wit_2_split_goal_spatial :: "bool" where
  "check_dict_case_return_wit_2_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id729::int. (\<forall> i0::int. (((((0 <= r_id729) & (r_id729 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id729 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id729 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_3 :: "bool" where
  "check_dict_case_return_wit_3 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id732::int. (\<forall> i0::int. (((((0 <= r_id732) & (r_id732 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id732 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id732 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id734::int. (((0 <= r_id734) & (r_id734 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id734 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id734 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id734 rows ([] :: int list) :: (int list))) - 1) (Znth r_id734 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id735::int. (\<forall> i0_id736::int. (((((0 <= r_id735) & (r_id735 < dict_size)) & (0 <= i0_id736)) & (i0_id736 < ((Zlength (Znth r_id735 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id736 (Znth r_id735 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_return_wit_3_split_goal_spatial :: "bool" where
  "check_dict_case_return_wit_3_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id738::int. (\<forall> i0::int. (((((0 <= r_id738) & (r_id738 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id738 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id738 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_4 :: "bool" where
  "check_dict_case_return_wit_4 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id741::int. (\<forall> i0::int. (((((0 <= r_id741) & (r_id741 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id741 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id741 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id743::int. (((0 <= r_id743) & (r_id743 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id743 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id743 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id743 rows ([] :: int list) :: (int list))) - 1) (Znth r_id743 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id744::int. (\<forall> i0_id745::int. (((((0 <= r_id744) & (r_id744 < dict_size)) & (0 <= i0_id745)) & (i0_id745 < ((Zlength (Znth r_id744 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id745 (Znth r_id744 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_return_wit_4_split_goal_spatial :: "bool" where
  "check_dict_case_return_wit_4_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id747::int. (\<forall> i0::int. (((((0 <= r_id747) & (r_id747 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id747 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id747 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_5 :: "bool" where
  "check_dict_case_return_wit_5 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id750::int. (\<forall> i0::int. (((((0 <= r_id750) & (r_id750 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id750 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id750 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id752::int. (((0 <= r_id752) & (r_id752 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id752 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id752 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id752 rows ([] :: int list) :: (int list))) - 1) (Znth r_id752 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id753::int. (\<forall> i0_id754::int. (((((0 <= r_id753) & (r_id753 < dict_size)) & (0 <= i0_id754)) & (i0_id754 < ((Zlength (Znth r_id753 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id754 (Znth r_id753 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_return_wit_5_split_goal_spatial :: "bool" where
  "check_dict_case_return_wit_5_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id756::int. (\<forall> i0::int. (((((0 <= r_id756) & (r_id756 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id756 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id756 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_6 :: "bool" where
  "check_dict_case_return_wit_6 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id759::int. (\<forall> i0::int. (((((0 <= r_id759) & (r_id759 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id759 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id759 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id761::int. (((0 <= r_id761) & (r_id761 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id761 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id761 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id761 rows ([] :: int list) :: (int list))) - 1) (Znth r_id761 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id762::int. (\<forall> i0_id763::int. (((((0 <= r_id762) & (r_id762 < dict_size)) & (0 <= i0_id763)) & (i0_id763 < ((Zlength (Znth r_id762 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id763 (Znth r_id762 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_return_wit_6_split_goal_spatial :: "bool" where
  "check_dict_case_return_wit_6_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id765::int. (\<forall> i0::int. (((((0 <= r_id765) & (r_id765 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id765 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id765 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_7 :: "bool" where
  "check_dict_case_return_wit_7 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((dict_size = 0) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id768::int. (\<forall> i::int. (((((0 <= k_id768) & (k_id768 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id768 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id768 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (CharPtrArray2.full keys dict_size rows)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_partial_solve_wit_1 :: "bool" where
  "check_dict_case_partial_solve_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      ((0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id771::int. (\<forall> i0::int. (((((0 <= r_id771) & (r_id771 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id771 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id771 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id773::int. (((0 <= r_id773) & (r_id773 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id773 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id773 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id773 rows ([] :: int list) :: (int list))) - 1) (Znth r_id773 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id774::int. (\<forall> i0_id775::int. (((((0 <= r_id774) & (r_id774 < dict_size)) & (0 <= i0_id775)) & (i0_id775 < ((Zlength (Znth r_id774 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id775 (Znth r_id774 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_2 :: "bool" where
  "check_dict_case_partial_solve_wit_2 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id777::int. (\<forall> i0::int. (((((0 <= r_id777) & (r_id777 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id777 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id777 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id779::int. (((0 <= r_id779) & (r_id779 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id779 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id779 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id779 rows ([] :: int list) :: (int list))) - 1) (Znth r_id779 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id780::int. (\<forall> i0_id781::int. (((((0 <= r_id780) & (r_id780 < dict_size)) & (0 <= i0_id781)) & (i0_id781 < ((Zlength (Znth r_id780 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id781 (Znth r_id780 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_3 :: "bool" where
  "check_dict_case_partial_solve_wit_3 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id783::int. (\<forall> i0::int. (((((0 <= r_id783) & (r_id783 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id783 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id783 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id785::int. (((0 <= r_id785) & (r_id785 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id785 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id785 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id785 rows ([] :: int list) :: (int list))) - 1) (Znth r_id785 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id786::int. (\<forall> i0_id787::int. (((((0 <= r_id786) & (r_id786 < dict_size)) & (0 <= i0_id787)) & (i0_id787 < ((Zlength (Znth r_id786 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id787 (Znth r_id786 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_4 :: "bool" where
  "check_dict_case_partial_solve_wit_4 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id789::int. (\<forall> i0::int. (((((0 <= r_id789) & (r_id789 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id789 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id789 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id791::int. (((0 <= r_id791) & (r_id791 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id791 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id791 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id791 rows ([] :: int list) :: (int list))) - 1) (Znth r_id791 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id792::int. (\<forall> i0_id793::int. (((((0 <= r_id792) & (r_id792 < dict_size)) & (0 <= i0_id793)) & (i0_id793 < ((Zlength (Znth r_id792 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id793 (Znth r_id792 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_5 :: "bool" where
  "check_dict_case_partial_solve_wit_5 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id795::int. (\<forall> i0::int. (((((0 <= r_id795) & (r_id795 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id795 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id795 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id797::int. (((0 <= r_id797) & (r_id797 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id797 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id797 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id797 rows ([] :: int list) :: (int list))) - 1) (Znth r_id797 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id798::int. (\<forall> i0_id799::int. (((((0 <= r_id798) & (r_id798 < dict_size)) & (0 <= i0_id799)) & (i0_id799 < ((Zlength (Znth r_id798 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id799 (Znth r_id798 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_6 :: "bool" where
  "check_dict_case_partial_solve_wit_6 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id801::int. (\<forall> i0::int. (((((0 <= r_id801) & (r_id801 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id801 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id801 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id803::int. (((0 <= r_id803) & (r_id803 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id803 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id803 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id803 rows ([] :: int list) :: (int list))) - 1) (Znth r_id803 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id804::int. (\<forall> i0_id805::int. (((((0 <= r_id804) & (r_id804 < dict_size)) & (0 <= i0_id805)) & (i0_id805 < ((Zlength (Znth r_id804 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id805 (Znth r_id804 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_7 :: "bool" where
  "check_dict_case_partial_solve_wit_7 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id807::int. (\<forall> i0::int. (((((0 <= r_id807) & (r_id807 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id807 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id807 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id809::int. (((0 <= r_id809) & (r_id809 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id809 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id809 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id809 rows ([] :: int list) :: (int list))) - 1) (Znth r_id809 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id810::int. (\<forall> i0_id811::int. (((((0 <= r_id810) & (r_id810 < dict_size)) & (0 <= i0_id811)) & (i0_id811 < ((Zlength (Znth r_id810 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id811 (Znth r_id810 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_8 :: "bool" where
  "check_dict_case_partial_solve_wit_8 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id813::int. (\<forall> i0::int. (((((0 <= r_id813) & (r_id813 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id813 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id813 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id815::int. (((0 <= r_id815) & (r_id815 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id815 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id815 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id815 rows ([] :: int list) :: (int list))) - 1) (Znth r_id815 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id816::int. (\<forall> i0_id817::int. (((((0 <= r_id816) & (r_id816 < dict_size)) & (0 <= i0_id817)) & (i0_id817 < ((Zlength (Znth r_id816 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id817 (Znth r_id816 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_9 :: "bool" where
  "check_dict_case_partial_solve_wit_9 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id819::int. (\<forall> i0::int. (((((0 <= r_id819) & (r_id819 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id819 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id819 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id821::int. (((0 <= r_id821) & (r_id821 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id821 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id821 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id821 rows ([] :: int list) :: (int list))) - 1) (Znth r_id821 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id822::int. (\<forall> i0_id823::int. (((((0 <= r_id822) & (r_id822 < dict_size)) & (0 <= i0_id823)) & (i0_id823 < ((Zlength (Znth r_id822 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id823 (Znth r_id822 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_10 :: "bool" where
  "check_dict_case_partial_solve_wit_10 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id825::int. (\<forall> i0::int. (((((0 <= r_id825) & (r_id825 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id825 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id825 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id827::int. (((0 <= r_id827) & (r_id827 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id827 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id827 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id827 rows ([] :: int list) :: (int list))) - 1) (Znth r_id827 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id828::int. (\<forall> i0_id829::int. (((((0 <= r_id828) & (r_id828 < dict_size)) & (0 <= i0_id829)) & (i0_id829 < ((Zlength (Znth r_id828 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id829 (Znth r_id828 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_11 :: "bool" where
  "check_dict_case_partial_solve_wit_11 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id831::int. (\<forall> i0::int. (((((0 <= r_id831) & (r_id831 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id831 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id831 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id833::int. (((0 <= r_id833) & (r_id833 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id833 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id833 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id833 rows ([] :: int list) :: (int list))) - 1) (Znth r_id833 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id834::int. (\<forall> i0_id835::int. (((((0 <= r_id834) & (r_id834 < dict_size)) & (0 <= i0_id835)) & (i0_id835 < ((Zlength (Znth r_id834 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id835 (Znth r_id834 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_12 :: "bool" where
  "check_dict_case_partial_solve_wit_12 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id837::int. (\<forall> i0::int. (((((0 <= r_id837) & (r_id837 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id837 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id837 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id839::int. (((0 <= r_id839) & (r_id839 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id839 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id839 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id839 rows ([] :: int list) :: (int list))) - 1) (Znth r_id839 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id840::int. (\<forall> i0_id841::int. (((((0 <= r_id840) & (r_id840 < dict_size)) & (0 <= i0_id841)) & (i0_id841 < ((Zlength (Znth r_id840 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id841 (Znth r_id840 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_13 :: "bool" where
  "check_dict_case_partial_solve_wit_13 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id843::int. (\<forall> i0::int. (((((0 <= r_id843) & (r_id843 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id843 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id843 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id845::int. (((0 <= r_id845) & (r_id845 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id845 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id845 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id845 rows ([] :: int list) :: (int list))) - 1) (Znth r_id845 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id846::int. (\<forall> i0_id847::int. (((((0 <= r_id846) & (r_id846 < dict_size)) & (0 <= i0_id847)) & (i0_id847 < ((Zlength (Znth r_id846 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id847 (Znth r_id846 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * sizeof(CHAR))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * sizeof(PTR))) # PTR |-> row_ptr)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "Znth", "Zlength", "CharArray.full", "CharPtrArray2.missing_i", "CharPtrArray2.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + CharPtrArray2D_goal_Operations  + ptr_array2_strategy_goal.ptr_array2_Strategy_Correct 
+
  assumes proof_of_check_dict_case_safety_wit_1: "check_dict_case_safety_wit_1"
  and proof_of_check_dict_case_safety_wit_2: "check_dict_case_safety_wit_2"
  and proof_of_check_dict_case_safety_wit_3: "check_dict_case_safety_wit_3"
  and proof_of_check_dict_case_safety_wit_4: "check_dict_case_safety_wit_4"
  and proof_of_check_dict_case_safety_wit_5: "check_dict_case_safety_wit_5"
  and proof_of_check_dict_case_safety_wit_6: "check_dict_case_safety_wit_6"
  and proof_of_check_dict_case_safety_wit_7: "check_dict_case_safety_wit_7"
  and proof_of_check_dict_case_safety_wit_8: "check_dict_case_safety_wit_8"
  and proof_of_check_dict_case_safety_wit_9: "check_dict_case_safety_wit_9"
  and proof_of_check_dict_case_safety_wit_10: "check_dict_case_safety_wit_10"
  and proof_of_check_dict_case_safety_wit_11: "check_dict_case_safety_wit_11"
  and proof_of_check_dict_case_safety_wit_12: "check_dict_case_safety_wit_12"
  and proof_of_check_dict_case_safety_wit_13: "check_dict_case_safety_wit_13"
  and proof_of_check_dict_case_safety_wit_14: "check_dict_case_safety_wit_14"
  and proof_of_check_dict_case_safety_wit_15: "check_dict_case_safety_wit_15"
  and proof_of_check_dict_case_safety_wit_16: "check_dict_case_safety_wit_16"
  and proof_of_check_dict_case_safety_wit_17: "check_dict_case_safety_wit_17"
  and proof_of_check_dict_case_safety_wit_18: "check_dict_case_safety_wit_18"
  and proof_of_check_dict_case_safety_wit_19: "check_dict_case_safety_wit_19"
  and proof_of_check_dict_case_safety_wit_20: "check_dict_case_safety_wit_20"
  and proof_of_check_dict_case_safety_wit_21: "check_dict_case_safety_wit_21"
  and proof_of_check_dict_case_safety_wit_22: "check_dict_case_safety_wit_22"
  and proof_of_check_dict_case_safety_wit_23: "check_dict_case_safety_wit_23"
  and proof_of_check_dict_case_safety_wit_24: "check_dict_case_safety_wit_24"
  and proof_of_check_dict_case_safety_wit_25: "check_dict_case_safety_wit_25"
  and proof_of_check_dict_case_safety_wit_26: "check_dict_case_safety_wit_26"
  and proof_of_check_dict_case_safety_wit_27: "check_dict_case_safety_wit_27"
  and proof_of_check_dict_case_safety_wit_28: "check_dict_case_safety_wit_28"
  and proof_of_check_dict_case_safety_wit_29: "check_dict_case_safety_wit_29"
  and proof_of_check_dict_case_safety_wit_30: "check_dict_case_safety_wit_30"
  and proof_of_check_dict_case_safety_wit_31: "check_dict_case_safety_wit_31"
  and proof_of_check_dict_case_safety_wit_32: "check_dict_case_safety_wit_32"
  and proof_of_check_dict_case_safety_wit_33: "check_dict_case_safety_wit_33"
  and proof_of_check_dict_case_safety_wit_34: "check_dict_case_safety_wit_34"
  and proof_of_check_dict_case_safety_wit_35: "check_dict_case_safety_wit_35"
  and proof_of_check_dict_case_safety_wit_36: "check_dict_case_safety_wit_36"
  and proof_of_check_dict_case_safety_wit_37: "check_dict_case_safety_wit_37"
  and proof_of_check_dict_case_safety_wit_38: "check_dict_case_safety_wit_38"
  and proof_of_check_dict_case_safety_wit_39: "check_dict_case_safety_wit_39"
  and proof_of_check_dict_case_safety_wit_40: "check_dict_case_safety_wit_40"
  and proof_of_check_dict_case_safety_wit_41: "check_dict_case_safety_wit_41"
  and proof_of_check_dict_case_safety_wit_42: "check_dict_case_safety_wit_42"
  and proof_of_check_dict_case_safety_wit_43: "check_dict_case_safety_wit_43"
  and proof_of_check_dict_case_safety_wit_44: "check_dict_case_safety_wit_44"
  and proof_of_check_dict_case_safety_wit_45: "check_dict_case_safety_wit_45"
  and proof_of_check_dict_case_entail_wit_1: "check_dict_case_entail_wit_1"
  and proof_of_check_dict_case_entail_wit_2: "check_dict_case_entail_wit_2"
  and proof_of_check_dict_case_entail_wit_3: "check_dict_case_entail_wit_3"
  and proof_of_check_dict_case_entail_wit_4: "check_dict_case_entail_wit_4"
  and proof_of_check_dict_case_entail_wit_5_1: "check_dict_case_entail_wit_5_1"
  and proof_of_check_dict_case_entail_wit_5_2: "check_dict_case_entail_wit_5_2"
  and proof_of_check_dict_case_entail_wit_6: "check_dict_case_entail_wit_6"
  and proof_of_check_dict_case_entail_wit_7: "check_dict_case_entail_wit_7"
  and proof_of_check_dict_case_return_wit_1: "check_dict_case_return_wit_1"
  and proof_of_check_dict_case_return_wit_2: "check_dict_case_return_wit_2"
  and proof_of_check_dict_case_return_wit_3: "check_dict_case_return_wit_3"
  and proof_of_check_dict_case_return_wit_4: "check_dict_case_return_wit_4"
  and proof_of_check_dict_case_return_wit_5: "check_dict_case_return_wit_5"
  and proof_of_check_dict_case_return_wit_6: "check_dict_case_return_wit_6"
  and proof_of_check_dict_case_return_wit_7: "check_dict_case_return_wit_7"
  and proof_of_check_dict_case_partial_solve_wit_1: "check_dict_case_partial_solve_wit_1"
  and proof_of_check_dict_case_partial_solve_wit_2: "check_dict_case_partial_solve_wit_2"
  and proof_of_check_dict_case_partial_solve_wit_3: "check_dict_case_partial_solve_wit_3"
  and proof_of_check_dict_case_partial_solve_wit_4: "check_dict_case_partial_solve_wit_4"
  and proof_of_check_dict_case_partial_solve_wit_5: "check_dict_case_partial_solve_wit_5"
  and proof_of_check_dict_case_partial_solve_wit_6: "check_dict_case_partial_solve_wit_6"
  and proof_of_check_dict_case_partial_solve_wit_7: "check_dict_case_partial_solve_wit_7"
  and proof_of_check_dict_case_partial_solve_wit_8: "check_dict_case_partial_solve_wit_8"
  and proof_of_check_dict_case_partial_solve_wit_9: "check_dict_case_partial_solve_wit_9"
  and proof_of_check_dict_case_partial_solve_wit_10: "check_dict_case_partial_solve_wit_10"
  and proof_of_check_dict_case_partial_solve_wit_11: "check_dict_case_partial_solve_wit_11"
  and proof_of_check_dict_case_partial_solve_wit_12: "check_dict_case_partial_solve_wit_12"
  and proof_of_check_dict_case_partial_solve_wit_13: "check_dict_case_partial_solve_wit_13"

end
