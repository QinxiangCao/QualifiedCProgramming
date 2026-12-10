theory P004_2008B_square_or_not_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P004_2008B_square_or_not_lib"
begin

named_theorems P004_2008B_square_or_not_goal_vc_proofs "Primary VC proofs"

locale P004_2008B_square_or_not_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i bits 0) = 48) | ((Znth i bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      ((  (&(''r'') # INT |->_)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((r + 1) * (r + 1)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((r + 1) * (r + 1)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((((r + 1) * (r + 1)) <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((((r + 1) * (r + 1)) <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      (((r * r) ~= n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      (((r * r) = n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int).
      ((i < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      ((  (&(''j'') # INT |->_)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id477::int. (((0 <= y_id477) & (y_id477 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id477 = 0)) | (y_id477 = (r - 1))) & ((Znth ((i * r) + y_id477) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id477 ~= 0)) & (y_id477 ~= (r - 1))) & ((Znth ((i * r) + y_id477) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''border'') # INT |->_)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id481::int. (((0 <= y_id481) & (y_id481 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id481 = 0)) | (y_id481 = (r - 1))) & ((Znth ((i * r) + y_id481) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id481 ~= 0)) & (y_id481 ~= (r - 1))) & ((Znth ((i * r) + y_id481) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''border'') # INT |->_)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id485::int. (((0 <= y_id485) & (y_id485 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id485 = 0)) | (y_id485 = (r - 1))) & ((Znth ((i * r) + y_id485) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id485 ~= 0)) & (y_id485 ~= (r - 1))) & ((Znth ((i * r) + y_id485) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''border'') # INT |->_)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id489::int. (((0 <= y_id489) & (y_id489 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id489 = 0)) | (y_id489 = (r - 1))) & ((Znth ((i * r) + y_id489) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id489 ~= 0)) & (y_id489 ~= (r - 1))) & ((Znth ((i * r) + y_id489) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''border'') # INT |->_)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id493::int. (((0 <= y_id493) & (y_id493 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id493 = 0)) | (y_id493 = (r - 1))) & ((Znth ((i * r) + y_id493) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id493 ~= 0)) & (y_id493 ~= (r - 1))) & ((Znth ((i * r) + y_id493) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''border'') # INT |->_)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id497::int. (((0 <= y_id497) & (y_id497 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id497 = 0)) | (y_id497 = (r - 1))) & ((Znth ((i * r) + y_id497) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id497 ~= 0)) & (y_id497 ~= (r - 1))) & ((Znth ((i * r) + y_id497) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''border'') # INT |->_)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_19 :: "bool" where
  "solver_safety_wit_19 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id501::int. (((0 <= y_id501) & (y_id501 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id501 = 0)) | (y_id501 = (r - 1))) & ((Znth ((i * r) + y_id501) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id501 ~= 0)) & (y_id501 ~= (r - 1))) & ((Znth ((i * r) + y_id501) bits 0) = 48))))) \<longrightarrow>
      ((  (undef_store_char &(''want''))
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_20 :: "bool" where
  "solver_safety_wit_20 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id505::int. (((0 <= y_id505) & (y_id505 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id505 = 0)) | (y_id505 = (r - 1))) & ((Znth ((i * r) + y_id505) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id505 ~= 0)) & (y_id505 ~= (r - 1))) & ((Znth ((i * r) + y_id505) bits 0) = 48))))) \<longrightarrow>
      ((  (undef_store_char &(''want''))
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_21 :: "bool" where
  "solver_safety_wit_21 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id509::int. (((0 <= y_id509) & (y_id509 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id509 = 0)) | (y_id509 = (r - 1))) & ((Znth ((i * r) + y_id509) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id509 ~= 0)) & (y_id509 ~= (r - 1))) & ((Znth ((i * r) + y_id509) bits 0) = 48))))) \<longrightarrow>
      ((  (undef_store_char &(''want''))
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_22 :: "bool" where
  "solver_safety_wit_22 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id513::int. (((0 <= y_id513) & (y_id513 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id513 = 0)) | (y_id513 = (r - 1))) & ((Znth ((i * r) + y_id513) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id513 ~= 0)) & (y_id513 ~= (r - 1))) & ((Znth ((i * r) + y_id513) bits 0) = 48))))) \<longrightarrow>
      ((  (undef_store_char &(''want''))
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_23 :: "bool" where
  "solver_safety_wit_23 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id517::int. (((0 <= y_id517) & (y_id517 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id517 = 0)) | (y_id517 = (r - 1))) & ((Znth ((i * r) + y_id517) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id517 ~= 0)) & (y_id517 ~= (r - 1))) & ((Znth ((i * r) + y_id517) bits 0) = 48))))) \<longrightarrow>
      ((  (undef_store_char &(''want''))
  ** (&(''border'') # INT |-> 0)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(48 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 48)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_24 :: "bool" where
  "solver_safety_wit_24 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id521::int. (((0 <= y_id521) & (y_id521 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id521 = 0)) | (y_id521 = (r - 1))) & ((Znth ((i * r) + y_id521) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id521 ~= 0)) & (y_id521 ~= (r - 1))) & ((Znth ((i * r) + y_id521) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 48)
  ** (&(''border'') # INT |-> 0)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((i * r) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * r) + j))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_25 :: "bool" where
  "solver_safety_wit_25 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id525::int. (((0 <= y_id525) & (y_id525 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id525 = 0)) | (y_id525 = (r - 1))) & ((Znth ((i * r) + y_id525) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id525 ~= 0)) & (y_id525 ~= (r - 1))) & ((Znth ((i * r) + y_id525) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((i * r) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * r) + j))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_26 :: "bool" where
  "solver_safety_wit_26 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id529::int. (((0 <= y_id529) & (y_id529 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id529 = 0)) | (y_id529 = (r - 1))) & ((Znth ((i * r) + y_id529) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id529 ~= 0)) & (y_id529 ~= (r - 1))) & ((Znth ((i * r) + y_id529) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((i * r) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * r) + j))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_27 :: "bool" where
  "solver_safety_wit_27 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id533::int. (((0 <= y_id533) & (y_id533 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id533 = 0)) | (y_id533 = (r - 1))) & ((Znth ((i * r) + y_id533) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id533 ~= 0)) & (y_id533 ~= (r - 1))) & ((Znth ((i * r) + y_id533) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((i * r) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * r) + j))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_28 :: "bool" where
  "solver_safety_wit_28 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id537::int. (((0 <= y_id537) & (y_id537 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id537 = 0)) | (y_id537 = (r - 1))) & ((Znth ((i * r) + y_id537) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id537 ~= 0)) & (y_id537 ~= (r - 1))) & ((Znth ((i * r) + y_id537) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((i * r) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * r) + j))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_29 :: "bool" where
  "solver_safety_wit_29 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id541::int. (((0 <= y_id541) & (y_id541 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id541 = 0)) | (y_id541 = (r - 1))) & ((Znth ((i * r) + y_id541) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id541 ~= 0)) & (y_id541 ~= (r - 1))) & ((Znth ((i * r) + y_id541) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 48)
  ** (&(''border'') # INT |-> 0)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_30 :: "bool" where
  "solver_safety_wit_30 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id545::int. (((0 <= y_id545) & (y_id545 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id545 = 0)) | (y_id545 = (r - 1))) & ((Znth ((i * r) + y_id545) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id545 ~= 0)) & (y_id545 ~= (r - 1))) & ((Znth ((i * r) + y_id545) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_31 :: "bool" where
  "solver_safety_wit_31 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id549::int. (((0 <= y_id549) & (y_id549 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id549 = 0)) | (y_id549 = (r - 1))) & ((Znth ((i * r) + y_id549) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id549 ~= 0)) & (y_id549 ~= (r - 1))) & ((Znth ((i * r) + y_id549) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_32 :: "bool" where
  "solver_safety_wit_32 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id553::int. (((0 <= y_id553) & (y_id553 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id553 = 0)) | (y_id553 = (r - 1))) & ((Znth ((i * r) + y_id553) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id553 ~= 0)) & (y_id553 ~= (r - 1))) & ((Znth ((i * r) + y_id553) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_33 :: "bool" where
  "solver_safety_wit_33 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id557::int. (((0 <= y_id557) & (y_id557 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id557 = 0)) | (y_id557 = (r - 1))) & ((Znth ((i * r) + y_id557) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id557 ~= 0)) & (y_id557 ~= (r - 1))) & ((Znth ((i * r) + y_id557) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_34 :: "bool" where
  "solver_safety_wit_34 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id561::int. (((0 <= y_id561) & (y_id561 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id561 = 0)) | (y_id561 = (r - 1))) & ((Znth ((i * r) + y_id561) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id561 ~= 0)) & (y_id561 ~= (r - 1))) & ((Znth ((i * r) + y_id561) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_35 :: "bool" where
  "solver_safety_wit_35 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id565::int. (((0 <= y_id565) & (y_id565 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id565 = 0)) | (y_id565 = (r - 1))) & ((Znth ((i * r) + y_id565) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id565 ~= 0)) & (y_id565 ~= (r - 1))) & ((Znth ((i * r) + y_id565) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_36 :: "bool" where
  "solver_safety_wit_36 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id569::int. (((0 <= y_id569) & (y_id569 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id569 = 0)) | (y_id569 = (r - 1))) & ((Znth ((i * r) + y_id569) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id569 ~= 0)) & (y_id569 ~= (r - 1))) & ((Znth ((i * r) + y_id569) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_37 :: "bool" where
  "solver_safety_wit_37 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id573::int. (((0 <= y_id573) & (y_id573 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id573 = 0)) | (y_id573 = (r - 1))) & ((Znth ((i * r) + y_id573) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id573 ~= 0)) & (y_id573 ~= (r - 1))) & ((Znth ((i * r) + y_id573) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_38 :: "bool" where
  "solver_safety_wit_38 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id577::int. (((0 <= y_id577) & (y_id577 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id577 = 0)) | (y_id577 = (r - 1))) & ((Znth ((i * r) + y_id577) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id577 ~= 0)) & (y_id577 ~= (r - 1))) & ((Znth ((i * r) + y_id577) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 48)
  ** (&(''border'') # INT |-> 0)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_39 :: "bool" where
  "solver_safety_wit_39 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id581::int. (((0 <= y_id581) & (y_id581 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id581 = 0)) | (y_id581 = (r - 1))) & ((Znth ((i * r) + y_id581) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id581 ~= 0)) & (y_id581 ~= (r - 1))) & ((Znth ((i * r) + y_id581) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_40 :: "bool" where
  "solver_safety_wit_40 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id585::int. (((0 <= y_id585) & (y_id585 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id585 = 0)) | (y_id585 = (r - 1))) & ((Znth ((i * r) + y_id585) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id585 ~= 0)) & (y_id585 ~= (r - 1))) & ((Znth ((i * r) + y_id585) bits 0) = 48))))) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_41 :: "bool" where
  "solver_safety_wit_41 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id589::int. (((0 <= y_id589) & (y_id589 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id589 = 0)) | (y_id589 = (r - 1))) & ((Znth ((i * r) + y_id589) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id589 ~= 0)) & (y_id589 ~= (r - 1))) & ((Znth ((i * r) + y_id589) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_42 :: "bool" where
  "solver_safety_wit_42 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id593::int. (((0 <= y_id593) & (y_id593 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id593 = 0)) | (y_id593 = (r - 1))) & ((Znth ((i * r) + y_id593) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id593 ~= 0)) & (y_id593 ~= (r - 1))) & ((Znth ((i * r) + y_id593) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_43 :: "bool" where
  "solver_safety_wit_43 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id597::int. (((0 <= y_id597) & (y_id597 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id597 = 0)) | (y_id597 = (r - 1))) & ((Znth ((i * r) + y_id597) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id597 ~= 0)) & (y_id597 ~= (r - 1))) & ((Znth ((i * r) + y_id597) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_44 :: "bool" where
  "solver_safety_wit_44 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id601::int. (((0 <= y_id601) & (y_id601 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id601 = 0)) | (y_id601 = (r - 1))) & ((Znth ((i * r) + y_id601) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id601 ~= 0)) & (y_id601 ~= (r - 1))) & ((Znth ((i * r) + y_id601) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_45 :: "bool" where
  "solver_safety_wit_45 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id605::int. (((0 <= y_id605) & (y_id605 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id605 = 0)) | (y_id605 = (r - 1))) & ((Znth ((i * r) + y_id605) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id605 ~= 0)) & (y_id605 ~= (r - 1))) & ((Znth ((i * r) + y_id605) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_46 :: "bool" where
  "solver_safety_wit_46 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id609::int. (((0 <= y_id609) & (y_id609 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id609 = 0)) | (y_id609 = (r - 1))) & ((Znth ((i * r) + y_id609) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id609 ~= 0)) & (y_id609 ~= (r - 1))) & ((Znth ((i * r) + y_id609) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_47 :: "bool" where
  "solver_safety_wit_47 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id613::int. (((0 <= y_id613) & (y_id613 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id613 = 0)) | (y_id613 = (r - 1))) & ((Znth ((i * r) + y_id613) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id613 ~= 0)) & (y_id613 ~= (r - 1))) & ((Znth ((i * r) + y_id613) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_48 :: "bool" where
  "solver_safety_wit_48 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id617::int. (((0 <= y_id617) & (y_id617 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id617 = 0)) | (y_id617 = (r - 1))) & ((Znth ((i * r) + y_id617) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id617 ~= 0)) & (y_id617 ~= (r - 1))) & ((Znth ((i * r) + y_id617) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_49 :: "bool" where
  "solver_safety_wit_49 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id621::int. (((0 <= y_id621) & (y_id621 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id621 = 0)) | (y_id621 = (r - 1))) & ((Znth ((i * r) + y_id621) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id621 ~= 0)) & (y_id621 ~= (r - 1))) & ((Znth ((i * r) + y_id621) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_50 :: "bool" where
  "solver_safety_wit_50 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id625::int. (((0 <= y_id625) & (y_id625 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id625 = 0)) | (y_id625 = (r - 1))) & ((Znth ((i * r) + y_id625) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id625 ~= 0)) & (y_id625 ~= (r - 1))) & ((Znth ((i * r) + y_id625) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_51 :: "bool" where
  "solver_safety_wit_51 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int).
      ((i >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i bits 0) = 48) | ((Znth i bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 447)\<rceil>\<^sub>p &&
  \<lceil>((0 * 0) <= n)\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((((r + 1) * (r + 1)) <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id632::int. (((0 <= k_id632) & (k_id632 < n)) \<longrightarrow> (((Znth k_id632 bits 0) = 48) | ((Znth k_id632 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (r + 1))\<rceil>\<^sub>p &&
  \<lceil>((r + 1) <= 447)\<rceil>\<^sub>p &&
  \<lceil>(((r + 1) * (r + 1)) <= n)\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))"

abbreviation solver_entail_wit_3 :: "bool" where
  "solver_entail_wit_3 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      (((r * r) = n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id634::int. (((0 <= k_id634) & (k_id634 < n)) \<longrightarrow> (((Znth k_id634 bits 0) = 48) | ((Znth k_id634 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < 0)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48))))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int).
      (((r * r) = n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id637::int. (((0 <= k_id637) & (k_id637 < n)) \<longrightarrow> (((Znth k_id637 bits 0) = 48) | ((Znth k_id637 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id638::int. (\<forall> y_id639::int. (((((0 <= x_id638) & (x_id638 < 0)) & (0 <= y_id639)) & (y_id639 < r)) \<longrightarrow> ((((((x_id638 = 0) | (x_id638 = (r - 1))) | (y_id639 = 0)) | (y_id639 = (r - 1))) & ((Znth ((x_id638 * r) + y_id639) bits 0) = 49)) | (((((x_id638 ~= 0) & (x_id638 ~= (r - 1))) & (y_id639 ~= 0)) & (y_id639 ~= (r - 1))) & ((Znth ((x_id638 * r) + y_id639) bits 0) = 48))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_split_goal_1 :: "bool" where
  "solver_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int).
      (((r * r) = n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < 0)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48))))))))"

abbreviation solver_entail_wit_4 :: "bool" where
  "solver_entail_wit_4 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int).
      ((i < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id646::int. (((0 <= k_id646) & (k_id646 < n)) \<longrightarrow> (((Znth k_id646 bits 0) = 48) | ((Znth k_id646 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id647::int. (\<forall> y_id648::int. (((((0 <= x_id647) & (x_id647 < i)) & (0 <= y_id648)) & (y_id648 < r)) \<longrightarrow> ((((((x_id647 = 0) | (x_id647 = (r - 1))) | (y_id648 = 0)) | (y_id648 = (r - 1))) & ((Znth ((x_id647 * r) + y_id648) bits 0) = 49)) | (((((x_id647 ~= 0) & (x_id647 ~= (r - 1))) & (y_id648 ~= 0)) & (y_id648 ~= (r - 1))) & ((Znth ((x_id647 * r) + y_id648) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id649::int. (((0 <= y_id649) & (y_id649 < 0)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id649 = 0)) | (y_id649 = (r - 1))) & ((Znth ((i * r) + y_id649) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id649 ~= 0)) & (y_id649 ~= (r - 1))) & ((Znth ((i * r) + y_id649) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int).
      ((i < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id650::int. (((0 <= k_id650) & (k_id650 < n)) \<longrightarrow> (((Znth k_id650 bits 0) = 48) | ((Znth k_id650 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x_id651::int. (\<forall> y_id652::int. (((((0 <= x_id651) & (x_id651 < i)) & (0 <= y_id652)) & (y_id652 < r)) \<longrightarrow> ((((((x_id651 = 0) | (x_id651 = (r - 1))) | (y_id652 = 0)) | (y_id652 = (r - 1))) & ((Znth ((x_id651 * r) + y_id652) bits 0) = 49)) | (((((x_id651 ~= 0) & (x_id651 ~= (r - 1))) & (y_id652 ~= 0)) & (y_id652 ~= (r - 1))) & ((Znth ((x_id651 * r) + y_id652) bits 0) = 48)))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> y_id653::int. (((0 <= y_id653) & (y_id653 < 0)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id653 = 0)) | (y_id653 = (r - 1))) & ((Znth ((i * r) + y_id653) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id653 ~= 0)) & (y_id653 ~= (r - 1))) & ((Znth ((i * r) + y_id653) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_split_goal_1 :: "bool" where
  "solver_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int).
      ((i < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id657::int. (((0 <= y_id657) & (y_id657 < 0)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id657 = 0)) | (y_id657 = (r - 1))) & ((Znth ((i * r) + y_id657) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id657 ~= 0)) & (y_id657 ~= (r - 1))) & ((Znth ((i * r) + y_id657) bits 0) = 48)))))))"

abbreviation solver_entail_wit_5_1 :: "bool" where
  "solver_entail_wit_5_1 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id661::int. (((0 <= y_id661) & (y_id661 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id661 = 0)) | (y_id661 = (r - 1))) & ((Znth ((i * r) + y_id661) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id661 ~= 0)) & (y_id661 ~= (r - 1))) & ((Znth ((i * r) + y_id661) bits 0) = 48))))) \<longrightarrow>
      ((  (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j = 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id662::int. (((0 <= k_id662) & (k_id662 < n)) \<longrightarrow> (((Znth k_id662 bits 0) = 48) | ((Znth k_id662 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id663::int. (\<forall> y_id664::int. (((((0 <= x_id663) & (x_id663 < i)) & (0 <= y_id664)) & (y_id664 < r)) \<longrightarrow> ((((((x_id663 = 0) | (x_id663 = (r - 1))) | (y_id664 = 0)) | (y_id664 = (r - 1))) & ((Znth ((x_id663 * r) + y_id664) bits 0) = 49)) | (((((x_id663 ~= 0) & (x_id663 ~= (r - 1))) & (y_id664 ~= 0)) & (y_id664 ~= (r - 1))) & ((Znth ((x_id663 * r) + y_id664) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id665::int. (((0 <= y_id665) & (y_id665 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id665 = 0)) | (y_id665 = (r - 1))) & ((Znth ((i * r) + y_id665) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id665 ~= 0)) & (y_id665 ~= (r - 1))) & ((Znth ((i * r) + y_id665) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id666::int. (((0 <= k_id666) & (k_id666 < n)) \<longrightarrow> (((Znth k_id666 bits 0) = 48) | ((Znth k_id666 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id667::int. (\<forall> y_id668::int. (((((0 <= x_id667) & (x_id667 < i)) & (0 <= y_id668)) & (y_id668 < r)) \<longrightarrow> ((((((x_id667 = 0) | (x_id667 = (r - 1))) | (y_id668 = 0)) | (y_id668 = (r - 1))) & ((Znth ((x_id667 * r) + y_id668) bits 0) = 49)) | (((((x_id667 ~= 0) & (x_id667 ~= (r - 1))) & (y_id668 ~= 0)) & (y_id668 ~= (r - 1))) & ((Znth ((x_id667 * r) + y_id668) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id669::int. (((0 <= y_id669) & (y_id669 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id669 = 0)) | (y_id669 = (r - 1))) & ((Znth ((i * r) + y_id669) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id669 ~= 0)) & (y_id669 ~= (r - 1))) & ((Znth ((i * r) + y_id669) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((i * r) + 0) < (r * r))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_1_split_goal_1 :: "bool" where
  "solver_entail_wit_5_1_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id673::int. (((0 <= y_id673) & (y_id673 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id673 = 0)) | (y_id673 = (r - 1))) & ((Znth ((i * r) + y_id673) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id673 ~= 0)) & (y_id673 ~= (r - 1))) & ((Znth ((i * r) + y_id673) bits 0) = 48))))) \<longrightarrow>
      (((i * r) + 0) < (r * r))))"

abbreviation solver_entail_wit_5_2 :: "bool" where
  "solver_entail_wit_5_2 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id677::int. (((0 <= y_id677) & (y_id677 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id677 = 0)) | (y_id677 = (r - 1))) & ((Znth ((i * r) + y_id677) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id677 ~= 0)) & (y_id677 ~= (r - 1))) & ((Znth ((i * r) + y_id677) bits 0) = 48))))) \<longrightarrow>
      ((  (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i = 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id678::int. (((0 <= k_id678) & (k_id678 < n)) \<longrightarrow> (((Znth k_id678 bits 0) = 48) | ((Znth k_id678 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id679::int. (\<forall> y_id680::int. (((((0 <= x_id679) & (x_id679 < i)) & (0 <= y_id680)) & (y_id680 < r)) \<longrightarrow> ((((((x_id679 = 0) | (x_id679 = (r - 1))) | (y_id680 = 0)) | (y_id680 = (r - 1))) & ((Znth ((x_id679 * r) + y_id680) bits 0) = 49)) | (((((x_id679 ~= 0) & (x_id679 ~= (r - 1))) & (y_id680 ~= 0)) & (y_id680 ~= (r - 1))) & ((Znth ((x_id679 * r) + y_id680) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id681::int. (((0 <= y_id681) & (y_id681 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id681 = 0)) | (y_id681 = (r - 1))) & ((Znth ((i * r) + y_id681) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id681 ~= 0)) & (y_id681 ~= (r - 1))) & ((Znth ((i * r) + y_id681) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)))))"

abbreviation solver_entail_wit_5_3 :: "bool" where
  "solver_entail_wit_5_3 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id685::int. (((0 <= y_id685) & (y_id685 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id685 = 0)) | (y_id685 = (r - 1))) & ((Znth ((i * r) + y_id685) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id685 ~= 0)) & (y_id685 ~= (r - 1))) & ((Znth ((i * r) + y_id685) bits 0) = 48))))) \<longrightarrow>
      ((  (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i = (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id686::int. (((0 <= k_id686) & (k_id686 < n)) \<longrightarrow> (((Znth k_id686 bits 0) = 48) | ((Znth k_id686 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id687::int. (\<forall> y_id688::int. (((((0 <= x_id687) & (x_id687 < i)) & (0 <= y_id688)) & (y_id688 < r)) \<longrightarrow> ((((((x_id687 = 0) | (x_id687 = (r - 1))) | (y_id688 = 0)) | (y_id688 = (r - 1))) & ((Znth ((x_id687 * r) + y_id688) bits 0) = 49)) | (((((x_id687 ~= 0) & (x_id687 ~= (r - 1))) & (y_id688 ~= 0)) & (y_id688 ~= (r - 1))) & ((Znth ((x_id687 * r) + y_id688) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id689::int. (((0 <= y_id689) & (y_id689 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id689 = 0)) | (y_id689 = (r - 1))) & ((Znth ((i * r) + y_id689) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id689 ~= 0)) & (y_id689 ~= (r - 1))) & ((Znth ((i * r) + y_id689) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id690::int. (((0 <= k_id690) & (k_id690 < n)) \<longrightarrow> (((Znth k_id690 bits 0) = 48) | ((Znth k_id690 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id691::int. (\<forall> y_id692::int. (((((0 <= x_id691) & (x_id691 < i)) & (0 <= y_id692)) & (y_id692 < r)) \<longrightarrow> ((((((x_id691 = 0) | (x_id691 = (r - 1))) | (y_id692 = 0)) | (y_id692 = (r - 1))) & ((Znth ((x_id691 * r) + y_id692) bits 0) = 49)) | (((((x_id691 ~= 0) & (x_id691 ~= (r - 1))) & (y_id692 ~= 0)) & (y_id692 ~= (r - 1))) & ((Znth ((x_id691 * r) + y_id692) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id693::int. (((0 <= y_id693) & (y_id693 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id693 = 0)) | (y_id693 = (r - 1))) & ((Znth ((i * r) + y_id693) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id693 ~= 0)) & (y_id693 ~= (r - 1))) & ((Znth ((i * r) + y_id693) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((r - 1) * r) + j) < (r * r))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_3_split_goal_1 :: "bool" where
  "solver_entail_wit_5_3_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id697::int. (((0 <= y_id697) & (y_id697 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id697 = 0)) | (y_id697 = (r - 1))) & ((Znth ((i * r) + y_id697) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id697 ~= 0)) & (y_id697 ~= (r - 1))) & ((Znth ((i * r) + y_id697) bits 0) = 48))))) \<longrightarrow>
      ((((r - 1) * r) + j) < (r * r))))"

abbreviation solver_entail_wit_5_4 :: "bool" where
  "solver_entail_wit_5_4 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id701::int. (((0 <= y_id701) & (y_id701 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id701 = 0)) | (y_id701 = (r - 1))) & ((Znth ((i * r) + y_id701) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id701 ~= 0)) & (y_id701 ~= (r - 1))) & ((Znth ((i * r) + y_id701) bits 0) = 48))))) \<longrightarrow>
      ((  (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j = (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id702::int. (((0 <= k_id702) & (k_id702 < n)) \<longrightarrow> (((Znth k_id702 bits 0) = 48) | ((Znth k_id702 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id703::int. (\<forall> y_id704::int. (((((0 <= x_id703) & (x_id703 < i)) & (0 <= y_id704)) & (y_id704 < r)) \<longrightarrow> ((((((x_id703 = 0) | (x_id703 = (r - 1))) | (y_id704 = 0)) | (y_id704 = (r - 1))) & ((Znth ((x_id703 * r) + y_id704) bits 0) = 49)) | (((((x_id703 ~= 0) & (x_id703 ~= (r - 1))) & (y_id704 ~= 0)) & (y_id704 ~= (r - 1))) & ((Znth ((x_id703 * r) + y_id704) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id705::int. (((0 <= y_id705) & (y_id705 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id705 = 0)) | (y_id705 = (r - 1))) & ((Znth ((i * r) + y_id705) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id705 ~= 0)) & (y_id705 ~= (r - 1))) & ((Znth ((i * r) + y_id705) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 49)
  ** (&(''border'') # INT |-> 1)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id706::int. (((0 <= k_id706) & (k_id706 < n)) \<longrightarrow> (((Znth k_id706 bits 0) = 48) | ((Znth k_id706 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id707::int. (\<forall> y_id708::int. (((((0 <= x_id707) & (x_id707 < i)) & (0 <= y_id708)) & (y_id708 < r)) \<longrightarrow> ((((((x_id707 = 0) | (x_id707 = (r - 1))) | (y_id708 = 0)) | (y_id708 = (r - 1))) & ((Znth ((x_id707 * r) + y_id708) bits 0) = 49)) | (((((x_id707 ~= 0) & (x_id707 ~= (r - 1))) & (y_id708 ~= 0)) & (y_id708 ~= (r - 1))) & ((Znth ((x_id707 * r) + y_id708) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id709::int. (((0 <= y_id709) & (y_id709 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id709 = 0)) | (y_id709 = (r - 1))) & ((Znth ((i * r) + y_id709) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id709 ~= 0)) & (y_id709 ~= (r - 1))) & ((Znth ((i * r) + y_id709) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((i * r) + (r - 1)) < (r * r))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_4_split_goal_1 :: "bool" where
  "solver_entail_wit_5_4_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id713::int. (((0 <= y_id713) & (y_id713 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id713 = 0)) | (y_id713 = (r - 1))) & ((Znth ((i * r) + y_id713) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id713 ~= 0)) & (y_id713 ~= (r - 1))) & ((Znth ((i * r) + y_id713) bits 0) = 48))))) \<longrightarrow>
      (((i * r) + (r - 1)) < (r * r))))"

abbreviation solver_entail_wit_5_5 :: "bool" where
  "solver_entail_wit_5_5 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id717::int. (((0 <= y_id717) & (y_id717 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id717 = 0)) | (y_id717 = (r - 1))) & ((Znth ((i * r) + y_id717) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id717 ~= 0)) & (y_id717 ~= (r - 1))) & ((Znth ((i * r) + y_id717) bits 0) = 48))))) \<longrightarrow>
      ((  (store_char &(''want'') 48)
  ** (&(''border'') # INT |-> 0)
  ** (&(''s'') # PTR |-> s)
  ** (&(''n'') # INT |-> n)
  ** (&(''r'') # INT |-> r)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id718::int. (((0 <= k_id718) & (k_id718 < n)) \<longrightarrow> (((Znth k_id718 bits 0) = 48) | ((Znth k_id718 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id719::int. (\<forall> y_id720::int. (((((0 <= x_id719) & (x_id719 < i)) & (0 <= y_id720)) & (y_id720 < r)) \<longrightarrow> ((((((x_id719 = 0) | (x_id719 = (r - 1))) | (y_id720 = 0)) | (y_id720 = (r - 1))) & ((Znth ((x_id719 * r) + y_id720) bits 0) = 49)) | (((((x_id719 ~= 0) & (x_id719 ~= (r - 1))) & (y_id720 ~= 0)) & (y_id720 ~= (r - 1))) & ((Znth ((x_id719 * r) + y_id720) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id721::int. (((0 <= y_id721) & (y_id721 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id721 = 0)) | (y_id721 = (r - 1))) & ((Znth ((i * r) + y_id721) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id721 ~= 0)) & (y_id721 ~= (r - 1))) & ((Znth ((i * r) + y_id721) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (&(''i'') # INT |-> i)
  ** (&(''r'') # INT |-> r)
  ** (&(''j'') # INT |-> j)
  ** (&(''n'') # INT |-> n)
  ** (store_char &(''want'') 48)
  ** (&(''border'') # INT |-> 0)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id722::int. (((0 <= k_id722) & (k_id722 < n)) \<longrightarrow> (((Znth k_id722 bits 0) = 48) | ((Znth k_id722 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id723::int. (\<forall> y_id724::int. (((((0 <= x_id723) & (x_id723 < i)) & (0 <= y_id724)) & (y_id724 < r)) \<longrightarrow> ((((((x_id723 = 0) | (x_id723 = (r - 1))) | (y_id724 = 0)) | (y_id724 = (r - 1))) & ((Znth ((x_id723 * r) + y_id724) bits 0) = 49)) | (((((x_id723 ~= 0) & (x_id723 ~= (r - 1))) & (y_id724 ~= 0)) & (y_id724 ~= (r - 1))) & ((Znth ((x_id723 * r) + y_id724) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id725::int. (((0 <= y_id725) & (y_id725 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id725 = 0)) | (y_id725 = (r - 1))) & ((Znth ((i * r) + y_id725) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id725 ~= 0)) & (y_id725 ~= (r - 1))) & ((Znth ((i * r) + y_id725) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((i * r) + j) < (r * r))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_5_split_goal_1 :: "bool" where
  "solver_entail_wit_5_5_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id729::int. (((0 <= y_id729) & (y_id729 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id729 = 0)) | (y_id729 = (r - 1))) & ((Znth ((i * r) + y_id729) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id729 ~= 0)) & (y_id729 ~= (r - 1))) & ((Znth ((i * r) + y_id729) bits 0) = 48))))) \<longrightarrow>
      (((i * r) + j) < (r * r))))"

abbreviation solver_entail_wit_6 :: "bool" where
  "solver_entail_wit_6 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id733::int. (((0 <= y_id733) & (y_id733 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id733 = 0)) | (y_id733 = (r - 1))) & ((Znth ((i * r) + y_id733) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id733 ~= 0)) & (y_id733 ~= (r - 1))) & ((Znth ((i * r) + y_id733) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id734::int. (((0 <= k_id734) & (k_id734 < n)) \<longrightarrow> (((Znth k_id734 bits 0) = 48) | ((Znth k_id734 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id735::int. (\<forall> y_id736::int. (((((0 <= x_id735) & (x_id735 < (i + 1))) & (0 <= y_id736)) & (y_id736 < r)) \<longrightarrow> ((((((x_id735 = 0) | (x_id735 = (r - 1))) | (y_id736 = 0)) | (y_id736 = (r - 1))) & ((Znth ((x_id735 * r) + y_id736) bits 0) = 49)) | (((((x_id735 ~= 0) & (x_id735 ~= (r - 1))) & (y_id736 ~= 0)) & (y_id736 ~= (r - 1))) & ((Znth ((x_id735 * r) + y_id736) bits 0) = 48))))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id737::int. (((0 <= k_id737) & (k_id737 < n)) \<longrightarrow> (((Znth k_id737 bits 0) = 48) | ((Znth k_id737 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id738::int. (\<forall> y_id739::int. (((((0 <= x_id738) & (x_id738 < i)) & (0 <= y_id739)) & (y_id739 < r)) \<longrightarrow> ((((((x_id738 = 0) | (x_id738 = (r - 1))) | (y_id739 = 0)) | (y_id739 = (r - 1))) & ((Znth ((x_id738 * r) + y_id739) bits 0) = 49)) | (((((x_id738 ~= 0) & (x_id738 ~= (r - 1))) & (y_id739 ~= 0)) & (y_id739 ~= (r - 1))) & ((Znth ((x_id738 * r) + y_id739) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id740::int. (((0 <= y_id740) & (y_id740 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id740 = 0)) | (y_id740 = (r - 1))) & ((Znth ((i * r) + y_id740) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id740 ~= 0)) & (y_id740 ~= (r - 1))) & ((Znth ((i * r) + y_id740) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id741::int. (\<forall> y_id742::int. (((((0 <= x_id741) & (x_id741 < (i + 1))) & (0 <= y_id742)) & (y_id742 < r)) \<longrightarrow> ((((((x_id741 = 0) | (x_id741 = (r - 1))) | (y_id742 = 0)) | (y_id742 = (r - 1))) & ((Znth ((x_id741 * r) + y_id742) bits 0) = 49)) | (((((x_id741 ~= 0) & (x_id741 ~= (r - 1))) & (y_id742 ~= 0)) & (y_id742 ~= (r - 1))) & ((Znth ((x_id741 * r) + y_id742) bits 0) = 48))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_6_split_goal_1 :: "bool" where
  "solver_entail_wit_6_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id746::int. (((0 <= y_id746) & (y_id746 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id746 = 0)) | (y_id746 = (r - 1))) & ((Znth ((i * r) + y_id746) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id746 ~= 0)) & (y_id746 ~= (r - 1))) & ((Znth ((i * r) + y_id746) bits 0) = 48))))) \<longrightarrow>
      (\<forall> x_id747::int. (\<forall> y_id748::int. (((((0 <= x_id747) & (x_id747 < (i + 1))) & (0 <= y_id748)) & (y_id748 < r)) \<longrightarrow> ((((((x_id747 = 0) | (x_id747 = (r - 1))) | (y_id748 = 0)) | (y_id748 = (r - 1))) & ((Znth ((x_id747 * r) + y_id748) bits 0) = 49)) | (((((x_id747 ~= 0) & (x_id747 ~= (r - 1))) & (y_id748 ~= 0)) & (y_id748 ~= (r - 1))) & ((Znth ((x_id747 * r) + y_id748) bits 0) = 48))))))))"

abbreviation solver_entail_wit_7_1 :: "bool" where
  "solver_entail_wit_7_1 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id752::int. (((0 <= y_id752) & (y_id752 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id752 = 0)) | (y_id752 = (r - 1))) & ((Znth ((i * r) + y_id752) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id752 ~= 0)) & (y_id752 ~= (r - 1))) & ((Znth ((i * r) + y_id752) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id753::int. (((0 <= k_id753) & (k_id753 < n)) \<longrightarrow> (((Znth k_id753 bits 0) = 48) | ((Znth k_id753 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id754::int. (\<forall> y_id755::int. (((((0 <= x_id754) & (x_id754 < i)) & (0 <= y_id755)) & (y_id755 < r)) \<longrightarrow> ((((((x_id754 = 0) | (x_id754 = (r - 1))) | (y_id755 = 0)) | (y_id755 = (r - 1))) & ((Znth ((x_id754 * r) + y_id755) bits 0) = 49)) | (((((x_id754 ~= 0) & (x_id754 ~= (r - 1))) & (y_id755 ~= 0)) & (y_id755 ~= (r - 1))) & ((Znth ((x_id754 * r) + y_id755) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id756::int. (((0 <= y_id756) & (y_id756 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id756 = 0)) | (y_id756 = (r - 1))) & ((Znth ((i * r) + y_id756) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id756 ~= 0)) & (y_id756 ~= (r - 1))) & ((Znth ((i * r) + y_id756) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id757::int. (((0 <= k_id757) & (k_id757 < n)) \<longrightarrow> (((Znth k_id757 bits 0) = 48) | ((Znth k_id757 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id758::int. (\<forall> y_id759::int. (((((0 <= x_id758) & (x_id758 < i)) & (0 <= y_id759)) & (y_id759 < r)) \<longrightarrow> ((((((x_id758 = 0) | (x_id758 = (r - 1))) | (y_id759 = 0)) | (y_id759 = (r - 1))) & ((Znth ((x_id758 * r) + y_id759) bits 0) = 49)) | (((((x_id758 ~= 0) & (x_id758 ~= (r - 1))) & (y_id759 ~= 0)) & (y_id759 ~= (r - 1))) & ((Znth ((x_id758 * r) + y_id759) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id760::int. (((0 <= y_id760) & (y_id760 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id760 = 0)) | (y_id760 = (r - 1))) & ((Znth ((i * r) + y_id760) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id760 ~= 0)) & (y_id760 ~= (r - 1))) & ((Znth ((i * r) + y_id760) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> y_id761::int. (((0 <= y_id761) & (y_id761 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id761 = 0)) | (y_id761 = (r - 1))) & ((Znth ((i * r) + y_id761) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id761 ~= 0)) & (y_id761 ~= (r - 1))) & ((Znth ((i * r) + y_id761) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_1_split_goal_1 :: "bool" where
  "solver_entail_wit_7_1_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id765::int. (((0 <= y_id765) & (y_id765 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id765 = 0)) | (y_id765 = (r - 1))) & ((Znth ((i * r) + y_id765) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id765 ~= 0)) & (y_id765 ~= (r - 1))) & ((Znth ((i * r) + y_id765) bits 0) = 48))))) \<longrightarrow>
      (\<forall> y_id766::int. (((0 <= y_id766) & (y_id766 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id766 = 0)) | (y_id766 = (r - 1))) & ((Znth ((i * r) + y_id766) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id766 ~= 0)) & (y_id766 ~= (r - 1))) & ((Znth ((i * r) + y_id766) bits 0) = 48)))))))"

abbreviation solver_entail_wit_7_2 :: "bool" where
  "solver_entail_wit_7_2 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id770::int. (((0 <= y_id770) & (y_id770 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id770 = 0)) | (y_id770 = (r - 1))) & ((Znth ((i * r) + y_id770) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id770 ~= 0)) & (y_id770 ~= (r - 1))) & ((Znth ((i * r) + y_id770) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id771::int. (((0 <= k_id771) & (k_id771 < n)) \<longrightarrow> (((Znth k_id771 bits 0) = 48) | ((Znth k_id771 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id772::int. (\<forall> y_id773::int. (((((0 <= x_id772) & (x_id772 < i)) & (0 <= y_id773)) & (y_id773 < r)) \<longrightarrow> ((((((x_id772 = 0) | (x_id772 = (r - 1))) | (y_id773 = 0)) | (y_id773 = (r - 1))) & ((Znth ((x_id772 * r) + y_id773) bits 0) = 49)) | (((((x_id772 ~= 0) & (x_id772 ~= (r - 1))) & (y_id773 ~= 0)) & (y_id773 ~= (r - 1))) & ((Znth ((x_id772 * r) + y_id773) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id774::int. (((0 <= y_id774) & (y_id774 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id774 = 0)) | (y_id774 = (r - 1))) & ((Znth ((i * r) + y_id774) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id774 ~= 0)) & (y_id774 ~= (r - 1))) & ((Znth ((i * r) + y_id774) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id775::int. (((0 <= k_id775) & (k_id775 < n)) \<longrightarrow> (((Znth k_id775 bits 0) = 48) | ((Znth k_id775 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id776::int. (\<forall> y_id777::int. (((((0 <= x_id776) & (x_id776 < i)) & (0 <= y_id777)) & (y_id777 < r)) \<longrightarrow> ((((((x_id776 = 0) | (x_id776 = (r - 1))) | (y_id777 = 0)) | (y_id777 = (r - 1))) & ((Znth ((x_id776 * r) + y_id777) bits 0) = 49)) | (((((x_id776 ~= 0) & (x_id776 ~= (r - 1))) & (y_id777 ~= 0)) & (y_id777 ~= (r - 1))) & ((Znth ((x_id776 * r) + y_id777) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id778::int. (((0 <= y_id778) & (y_id778 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id778 = 0)) | (y_id778 = (r - 1))) & ((Znth ((i * r) + y_id778) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id778 ~= 0)) & (y_id778 ~= (r - 1))) & ((Znth ((i * r) + y_id778) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> y_id779::int. (((0 <= y_id779) & (y_id779 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id779 = 0)) | (y_id779 = (r - 1))) & ((Znth ((i * r) + y_id779) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id779 ~= 0)) & (y_id779 ~= (r - 1))) & ((Znth ((i * r) + y_id779) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_2_split_goal_1 :: "bool" where
  "solver_entail_wit_7_2_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id783::int. (((0 <= y_id783) & (y_id783 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id783 = 0)) | (y_id783 = (r - 1))) & ((Znth ((i * r) + y_id783) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id783 ~= 0)) & (y_id783 ~= (r - 1))) & ((Znth ((i * r) + y_id783) bits 0) = 48))))) \<longrightarrow>
      (\<forall> y_id784::int. (((0 <= y_id784) & (y_id784 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id784 = 0)) | (y_id784 = (r - 1))) & ((Znth ((i * r) + y_id784) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id784 ~= 0)) & (y_id784 ~= (r - 1))) & ((Znth ((i * r) + y_id784) bits 0) = 48)))))))"

abbreviation solver_entail_wit_7_3 :: "bool" where
  "solver_entail_wit_7_3 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id788::int. (((0 <= y_id788) & (y_id788 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id788 = 0)) | (y_id788 = (r - 1))) & ((Znth ((i * r) + y_id788) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id788 ~= 0)) & (y_id788 ~= (r - 1))) & ((Znth ((i * r) + y_id788) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id789::int. (((0 <= k_id789) & (k_id789 < n)) \<longrightarrow> (((Znth k_id789 bits 0) = 48) | ((Znth k_id789 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id790::int. (\<forall> y_id791::int. (((((0 <= x_id790) & (x_id790 < i)) & (0 <= y_id791)) & (y_id791 < r)) \<longrightarrow> ((((((x_id790 = 0) | (x_id790 = (r - 1))) | (y_id791 = 0)) | (y_id791 = (r - 1))) & ((Znth ((x_id790 * r) + y_id791) bits 0) = 49)) | (((((x_id790 ~= 0) & (x_id790 ~= (r - 1))) & (y_id791 ~= 0)) & (y_id791 ~= (r - 1))) & ((Znth ((x_id790 * r) + y_id791) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id792::int. (((0 <= y_id792) & (y_id792 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id792 = 0)) | (y_id792 = (r - 1))) & ((Znth ((i * r) + y_id792) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id792 ~= 0)) & (y_id792 ~= (r - 1))) & ((Znth ((i * r) + y_id792) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id793::int. (((0 <= k_id793) & (k_id793 < n)) \<longrightarrow> (((Znth k_id793 bits 0) = 48) | ((Znth k_id793 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id794::int. (\<forall> y_id795::int. (((((0 <= x_id794) & (x_id794 < i)) & (0 <= y_id795)) & (y_id795 < r)) \<longrightarrow> ((((((x_id794 = 0) | (x_id794 = (r - 1))) | (y_id795 = 0)) | (y_id795 = (r - 1))) & ((Znth ((x_id794 * r) + y_id795) bits 0) = 49)) | (((((x_id794 ~= 0) & (x_id794 ~= (r - 1))) & (y_id795 ~= 0)) & (y_id795 ~= (r - 1))) & ((Znth ((x_id794 * r) + y_id795) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id796::int. (((0 <= y_id796) & (y_id796 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id796 = 0)) | (y_id796 = (r - 1))) & ((Znth ((i * r) + y_id796) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id796 ~= 0)) & (y_id796 ~= (r - 1))) & ((Znth ((i * r) + y_id796) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> y_id797::int. (((0 <= y_id797) & (y_id797 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id797 = 0)) | (y_id797 = (r - 1))) & ((Znth ((i * r) + y_id797) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id797 ~= 0)) & (y_id797 ~= (r - 1))) & ((Znth ((i * r) + y_id797) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_3_split_goal_1 :: "bool" where
  "solver_entail_wit_7_3_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id801::int. (((0 <= y_id801) & (y_id801 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id801 = 0)) | (y_id801 = (r - 1))) & ((Znth ((i * r) + y_id801) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id801 ~= 0)) & (y_id801 ~= (r - 1))) & ((Znth ((i * r) + y_id801) bits 0) = 48))))) \<longrightarrow>
      (\<forall> y_id802::int. (((0 <= y_id802) & (y_id802 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id802 = 0)) | (y_id802 = (r - 1))) & ((Znth ((i * r) + y_id802) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id802 ~= 0)) & (y_id802 ~= (r - 1))) & ((Znth ((i * r) + y_id802) bits 0) = 48)))))))"

abbreviation solver_entail_wit_7_4 :: "bool" where
  "solver_entail_wit_7_4 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id806::int. (((0 <= y_id806) & (y_id806 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id806 = 0)) | (y_id806 = (r - 1))) & ((Znth ((i * r) + y_id806) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id806 ~= 0)) & (y_id806 ~= (r - 1))) & ((Znth ((i * r) + y_id806) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id807::int. (((0 <= k_id807) & (k_id807 < n)) \<longrightarrow> (((Znth k_id807 bits 0) = 48) | ((Znth k_id807 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id808::int. (\<forall> y_id809::int. (((((0 <= x_id808) & (x_id808 < i)) & (0 <= y_id809)) & (y_id809 < r)) \<longrightarrow> ((((((x_id808 = 0) | (x_id808 = (r - 1))) | (y_id809 = 0)) | (y_id809 = (r - 1))) & ((Znth ((x_id808 * r) + y_id809) bits 0) = 49)) | (((((x_id808 ~= 0) & (x_id808 ~= (r - 1))) & (y_id809 ~= 0)) & (y_id809 ~= (r - 1))) & ((Znth ((x_id808 * r) + y_id809) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id810::int. (((0 <= y_id810) & (y_id810 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id810 = 0)) | (y_id810 = (r - 1))) & ((Znth ((i * r) + y_id810) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id810 ~= 0)) & (y_id810 ~= (r - 1))) & ((Znth ((i * r) + y_id810) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id811::int. (((0 <= k_id811) & (k_id811 < n)) \<longrightarrow> (((Znth k_id811 bits 0) = 48) | ((Znth k_id811 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id812::int. (\<forall> y_id813::int. (((((0 <= x_id812) & (x_id812 < i)) & (0 <= y_id813)) & (y_id813 < r)) \<longrightarrow> ((((((x_id812 = 0) | (x_id812 = (r - 1))) | (y_id813 = 0)) | (y_id813 = (r - 1))) & ((Znth ((x_id812 * r) + y_id813) bits 0) = 49)) | (((((x_id812 ~= 0) & (x_id812 ~= (r - 1))) & (y_id813 ~= 0)) & (y_id813 ~= (r - 1))) & ((Znth ((x_id812 * r) + y_id813) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id814::int. (((0 <= y_id814) & (y_id814 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id814 = 0)) | (y_id814 = (r - 1))) & ((Znth ((i * r) + y_id814) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id814 ~= 0)) & (y_id814 ~= (r - 1))) & ((Znth ((i * r) + y_id814) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> y_id815::int. (((0 <= y_id815) & (y_id815 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id815 = 0)) | (y_id815 = (r - 1))) & ((Znth ((i * r) + y_id815) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id815 ~= 0)) & (y_id815 ~= (r - 1))) & ((Znth ((i * r) + y_id815) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_4_split_goal_1 :: "bool" where
  "solver_entail_wit_7_4_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id819::int. (((0 <= y_id819) & (y_id819 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id819 = 0)) | (y_id819 = (r - 1))) & ((Znth ((i * r) + y_id819) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id819 ~= 0)) & (y_id819 ~= (r - 1))) & ((Znth ((i * r) + y_id819) bits 0) = 48))))) \<longrightarrow>
      (\<forall> y_id820::int. (((0 <= y_id820) & (y_id820 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id820 = 0)) | (y_id820 = (r - 1))) & ((Znth ((i * r) + y_id820) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id820 ~= 0)) & (y_id820 ~= (r - 1))) & ((Znth ((i * r) + y_id820) bits 0) = 48)))))))"

abbreviation solver_entail_wit_7_5 :: "bool" where
  "solver_entail_wit_7_5 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id824::int. (((0 <= y_id824) & (y_id824 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id824 = 0)) | (y_id824 = (r - 1))) & ((Znth ((i * r) + y_id824) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id824 ~= 0)) & (y_id824 ~= (r - 1))) & ((Znth ((i * r) + y_id824) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id825::int. (((0 <= k_id825) & (k_id825 < n)) \<longrightarrow> (((Znth k_id825 bits 0) = 48) | ((Znth k_id825 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id826::int. (\<forall> y_id827::int. (((((0 <= x_id826) & (x_id826 < i)) & (0 <= y_id827)) & (y_id827 < r)) \<longrightarrow> ((((((x_id826 = 0) | (x_id826 = (r - 1))) | (y_id827 = 0)) | (y_id827 = (r - 1))) & ((Znth ((x_id826 * r) + y_id827) bits 0) = 49)) | (((((x_id826 ~= 0) & (x_id826 ~= (r - 1))) & (y_id827 ~= 0)) & (y_id827 ~= (r - 1))) & ((Znth ((x_id826 * r) + y_id827) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id828::int. (((0 <= y_id828) & (y_id828 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id828 = 0)) | (y_id828 = (r - 1))) & ((Znth ((i * r) + y_id828) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id828 ~= 0)) & (y_id828 ~= (r - 1))) & ((Znth ((i * r) + y_id828) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int).
      ((i >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int).
      ((i >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id832::int. (((0 <= k_id832) & (k_id832 < n)) \<longrightarrow> (((Znth k_id832 bits 0) = 48) | ((Znth k_id832 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x_id833::int. (\<forall> y_id834::int. (((((0 <= x_id833) & (x_id833 < i)) & (0 <= y_id834)) & (y_id834 < r)) \<longrightarrow> ((((((x_id833 = 0) | (x_id833 = (r - 1))) | (y_id834 = 0)) | (y_id834 = (r - 1))) & ((Znth ((x_id833 * r) + y_id834) bits 0) = 49)) | (((((x_id833 ~= 0) & (x_id833 ~= (r - 1))) & (y_id834 ~= 0)) & (y_id834 ~= (r - 1))) & ((Znth ((x_id833 * r) + y_id834) bits 0) = 48)))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int).
      ((i >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (Spec bits (1::int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id841::int. (((0 <= y_id841) & (y_id841 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id841 = 0)) | (y_id841 = (r - 1))) & ((Znth ((i * r) + y_id841) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id841 ~= 0)) & (y_id841 ~= (r - 1))) & ((Znth ((i * r) + y_id841) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id842::int. (((0 <= k_id842) & (k_id842 < n)) \<longrightarrow> (((Znth k_id842 bits 0) = 48) | ((Znth k_id842 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id843::int. (\<forall> y_id844::int. (((((0 <= x_id843) & (x_id843 < i)) & (0 <= y_id844)) & (y_id844 < r)) \<longrightarrow> ((((((x_id843 = 0) | (x_id843 = (r - 1))) | (y_id844 = 0)) | (y_id844 = (r - 1))) & ((Znth ((x_id843 * r) + y_id844) bits 0) = 49)) | (((((x_id843 ~= 0) & (x_id843 ~= (r - 1))) & (y_id844 ~= 0)) & (y_id844 ~= (r - 1))) & ((Znth ((x_id843 * r) + y_id844) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id845::int. (((0 <= y_id845) & (y_id845 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id845 = 0)) | (y_id845 = (r - 1))) & ((Znth ((i * r) + y_id845) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id845 ~= 0)) & (y_id845 ~= (r - 1))) & ((Znth ((i * r) + y_id845) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id849::int. (((0 <= y_id849) & (y_id849 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id849 = 0)) | (y_id849 = (r - 1))) & ((Znth ((i * r) + y_id849) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id849 ~= 0)) & (y_id849 ~= (r - 1))) & ((Znth ((i * r) + y_id849) bits 0) = 48))))) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id853::int. (((0 <= y_id853) & (y_id853 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id853 = 0)) | (y_id853 = (r - 1))) & ((Znth ((i * r) + y_id853) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id853 ~= 0)) & (y_id853 ~= (r - 1))) & ((Znth ((i * r) + y_id853) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id854::int. (((0 <= k_id854) & (k_id854 < n)) \<longrightarrow> (((Znth k_id854 bits 0) = 48) | ((Znth k_id854 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id855::int. (\<forall> y_id856::int. (((((0 <= x_id855) & (x_id855 < i)) & (0 <= y_id856)) & (y_id856 < r)) \<longrightarrow> ((((((x_id855 = 0) | (x_id855 = (r - 1))) | (y_id856 = 0)) | (y_id856 = (r - 1))) & ((Znth ((x_id855 * r) + y_id856) bits 0) = 49)) | (((((x_id855 ~= 0) & (x_id855 ~= (r - 1))) & (y_id856 ~= 0)) & (y_id856 ~= (r - 1))) & ((Znth ((x_id855 * r) + y_id856) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id857::int. (((0 <= y_id857) & (y_id857 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id857 = 0)) | (y_id857 = (r - 1))) & ((Znth ((i * r) + y_id857) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id857 ~= 0)) & (y_id857 ~= (r - 1))) & ((Znth ((i * r) + y_id857) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3_split_goal_1 :: "bool" where
  "solver_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id861::int. (((0 <= y_id861) & (y_id861 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id861 = 0)) | (y_id861 = (r - 1))) & ((Znth ((i * r) + y_id861) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id861 ~= 0)) & (y_id861 ~= (r - 1))) & ((Znth ((i * r) + y_id861) bits 0) = 48))))) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_return_wit_4 :: "bool" where
  "solver_return_wit_4 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id865::int. (((0 <= y_id865) & (y_id865 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id865 = 0)) | (y_id865 = (r - 1))) & ((Znth ((i * r) + y_id865) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id865 ~= 0)) & (y_id865 ~= (r - 1))) & ((Znth ((i * r) + y_id865) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id866::int. (((0 <= k_id866) & (k_id866 < n)) \<longrightarrow> (((Znth k_id866 bits 0) = 48) | ((Znth k_id866 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id867::int. (\<forall> y_id868::int. (((((0 <= x_id867) & (x_id867 < i)) & (0 <= y_id868)) & (y_id868 < r)) \<longrightarrow> ((((((x_id867 = 0) | (x_id867 = (r - 1))) | (y_id868 = 0)) | (y_id868 = (r - 1))) & ((Znth ((x_id867 * r) + y_id868) bits 0) = 49)) | (((((x_id867 ~= 0) & (x_id867 ~= (r - 1))) & (y_id868 ~= 0)) & (y_id868 ~= (r - 1))) & ((Znth ((x_id867 * r) + y_id868) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id869::int. (((0 <= y_id869) & (y_id869 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id869 = 0)) | (y_id869 = (r - 1))) & ((Znth ((i * r) + y_id869) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id869 ~= 0)) & (y_id869 ~= (r - 1))) & ((Znth ((i * r) + y_id869) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_4_split_goal_1 :: "bool" where
  "solver_return_wit_4_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id873::int. (((0 <= y_id873) & (y_id873 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id873 = 0)) | (y_id873 = (r - 1))) & ((Znth ((i * r) + y_id873) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id873 ~= 0)) & (y_id873 ~= (r - 1))) & ((Znth ((i * r) + y_id873) bits 0) = 48))))) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_return_wit_5 :: "bool" where
  "solver_return_wit_5 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id877::int. (((0 <= y_id877) & (y_id877 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id877 = 0)) | (y_id877 = (r - 1))) & ((Znth ((i * r) + y_id877) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id877 ~= 0)) & (y_id877 ~= (r - 1))) & ((Znth ((i * r) + y_id877) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id878::int. (((0 <= k_id878) & (k_id878 < n)) \<longrightarrow> (((Znth k_id878 bits 0) = 48) | ((Znth k_id878 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id879::int. (\<forall> y_id880::int. (((((0 <= x_id879) & (x_id879 < i)) & (0 <= y_id880)) & (y_id880 < r)) \<longrightarrow> ((((((x_id879 = 0) | (x_id879 = (r - 1))) | (y_id880 = 0)) | (y_id880 = (r - 1))) & ((Znth ((x_id879 * r) + y_id880) bits 0) = 49)) | (((((x_id879 ~= 0) & (x_id879 ~= (r - 1))) & (y_id880 ~= 0)) & (y_id880 ~= (r - 1))) & ((Znth ((x_id879 * r) + y_id880) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id881::int. (((0 <= y_id881) & (y_id881 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id881 = 0)) | (y_id881 = (r - 1))) & ((Znth ((i * r) + y_id881) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id881 ~= 0)) & (y_id881 ~= (r - 1))) & ((Znth ((i * r) + y_id881) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_5_split_goal_1 :: "bool" where
  "solver_return_wit_5_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id885::int. (((0 <= y_id885) & (y_id885 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id885 = 0)) | (y_id885 = (r - 1))) & ((Znth ((i * r) + y_id885) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id885 ~= 0)) & (y_id885 ~= (r - 1))) & ((Znth ((i * r) + y_id885) bits 0) = 48))))) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_return_wit_6 :: "bool" where
  "solver_return_wit_6 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id889::int. (((0 <= y_id889) & (y_id889 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id889 = 0)) | (y_id889 = (r - 1))) & ((Znth ((i * r) + y_id889) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id889 ~= 0)) & (y_id889 ~= (r - 1))) & ((Znth ((i * r) + y_id889) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id890::int. (((0 <= k_id890) & (k_id890 < n)) \<longrightarrow> (((Znth k_id890 bits 0) = 48) | ((Znth k_id890 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id891::int. (\<forall> y_id892::int. (((((0 <= x_id891) & (x_id891 < i)) & (0 <= y_id892)) & (y_id892 < r)) \<longrightarrow> ((((((x_id891 = 0) | (x_id891 = (r - 1))) | (y_id892 = 0)) | (y_id892 = (r - 1))) & ((Znth ((x_id891 * r) + y_id892) bits 0) = 49)) | (((((x_id891 ~= 0) & (x_id891 ~= (r - 1))) & (y_id892 ~= 0)) & (y_id892 ~= (r - 1))) & ((Znth ((x_id891 * r) + y_id892) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id893::int. (((0 <= y_id893) & (y_id893 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id893 = 0)) | (y_id893 = (r - 1))) & ((Znth ((i * r) + y_id893) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id893 ~= 0)) & (y_id893 ~= (r - 1))) & ((Znth ((i * r) + y_id893) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_6_split_goal_1 :: "bool" where
  "solver_return_wit_6_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id897::int. (((0 <= y_id897) & (y_id897 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id897 = 0)) | (y_id897 = (r - 1))) & ((Znth ((i * r) + y_id897) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id897 ~= 0)) & (y_id897 ~= (r - 1))) & ((Znth ((i * r) + y_id897) bits 0) = 48))))) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_return_wit_7 :: "bool" where
  "solver_return_wit_7 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      (((r * r) ~= n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int).
      (((r * r) ~= n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id899::int. (((0 <= k_id899) & (k_id899 < n)) \<longrightarrow> (((Znth k_id899 bits 0) = 48) | ((Znth k_id899 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_7_split_goal_1 :: "bool" where
  "solver_return_wit_7_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int).
      (((r * r) ~= n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id904::int. (((0 <= y_id904) & (y_id904 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id904 = 0)) | (y_id904 = (r - 1))) & ((Znth ((i * r) + y_id904) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id904 ~= 0)) & (y_id904 ~= (r - 1))) & ((Znth ((i * r) + y_id904) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j = 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id905::int. (((0 <= k_id905) & (k_id905 < n)) \<longrightarrow> (((Znth k_id905 bits 0) = 48) | ((Znth k_id905 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id906::int. (\<forall> y_id907::int. (((((0 <= x_id906) & (x_id906 < i)) & (0 <= y_id907)) & (y_id907 < r)) \<longrightarrow> ((((((x_id906 = 0) | (x_id906 = (r - 1))) | (y_id907 = 0)) | (y_id907 = (r - 1))) & ((Znth ((x_id906 * r) + y_id907) bits 0) = 49)) | (((((x_id906 ~= 0) & (x_id906 ~= (r - 1))) & (y_id907 ~= 0)) & (y_id907 ~= (r - 1))) & ((Znth ((x_id906 * r) + y_id907) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id908::int. (((0 <= y_id908) & (y_id908 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id908 = 0)) | (y_id908 = (r - 1))) & ((Znth ((i * r) + y_id908) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id908 ~= 0)) & (y_id908 ~= (r - 1))) & ((Znth ((i * r) + y_id908) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (store_char (s + (((i * r) + j) * sizeof(CHAR))) (Znth ((i * r) + j) bits 0))
  ** (CharArray.missing_i s ((i * r) + j) (0::int) n bits)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id912::int. (((0 <= y_id912) & (y_id912 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id912 = 0)) | (y_id912 = (r - 1))) & ((Znth ((i * r) + y_id912) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id912 ~= 0)) & (y_id912 ~= (r - 1))) & ((Znth ((i * r) + y_id912) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i = 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id913::int. (((0 <= k_id913) & (k_id913 < n)) \<longrightarrow> (((Znth k_id913 bits 0) = 48) | ((Znth k_id913 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id914::int. (\<forall> y_id915::int. (((((0 <= x_id914) & (x_id914 < i)) & (0 <= y_id915)) & (y_id915 < r)) \<longrightarrow> ((((((x_id914 = 0) | (x_id914 = (r - 1))) | (y_id915 = 0)) | (y_id915 = (r - 1))) & ((Znth ((x_id914 * r) + y_id915) bits 0) = 49)) | (((((x_id914 ~= 0) & (x_id914 ~= (r - 1))) & (y_id915 ~= 0)) & (y_id915 ~= (r - 1))) & ((Znth ((x_id914 * r) + y_id915) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id916::int. (((0 <= y_id916) & (y_id916 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id916 = 0)) | (y_id916 = (r - 1))) & ((Znth ((i * r) + y_id916) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id916 ~= 0)) & (y_id916 ~= (r - 1))) & ((Znth ((i * r) + y_id916) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (store_char (s + (((i * r) + j) * sizeof(CHAR))) (Znth ((i * r) + j) bits 0))
  ** (CharArray.missing_i s ((i * r) + j) (0::int) n bits)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id920::int. (((0 <= y_id920) & (y_id920 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id920 = 0)) | (y_id920 = (r - 1))) & ((Znth ((i * r) + y_id920) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id920 ~= 0)) & (y_id920 ~= (r - 1))) & ((Znth ((i * r) + y_id920) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i = (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id921::int. (((0 <= k_id921) & (k_id921 < n)) \<longrightarrow> (((Znth k_id921 bits 0) = 48) | ((Znth k_id921 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id922::int. (\<forall> y_id923::int. (((((0 <= x_id922) & (x_id922 < i)) & (0 <= y_id923)) & (y_id923 < r)) \<longrightarrow> ((((((x_id922 = 0) | (x_id922 = (r - 1))) | (y_id923 = 0)) | (y_id923 = (r - 1))) & ((Znth ((x_id922 * r) + y_id923) bits 0) = 49)) | (((((x_id922 ~= 0) & (x_id922 ~= (r - 1))) & (y_id923 ~= 0)) & (y_id923 ~= (r - 1))) & ((Znth ((x_id922 * r) + y_id923) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id924::int. (((0 <= y_id924) & (y_id924 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id924 = 0)) | (y_id924 = (r - 1))) & ((Znth ((i * r) + y_id924) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id924 ~= 0)) & (y_id924 ~= (r - 1))) & ((Znth ((i * r) + y_id924) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (store_char (s + (((i * r) + j) * sizeof(CHAR))) (Znth ((i * r) + j) bits 0))
  ** (CharArray.missing_i s ((i * r) + j) (0::int) n bits)))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id928::int. (((0 <= y_id928) & (y_id928 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id928 = 0)) | (y_id928 = (r - 1))) & ((Znth ((i * r) + y_id928) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id928 ~= 0)) & (y_id928 ~= (r - 1))) & ((Znth ((i * r) + y_id928) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j = (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id929::int. (((0 <= k_id929) & (k_id929 < n)) \<longrightarrow> (((Znth k_id929 bits 0) = 48) | ((Znth k_id929 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id930::int. (\<forall> y_id931::int. (((((0 <= x_id930) & (x_id930 < i)) & (0 <= y_id931)) & (y_id931 < r)) \<longrightarrow> ((((((x_id930 = 0) | (x_id930 = (r - 1))) | (y_id931 = 0)) | (y_id931 = (r - 1))) & ((Znth ((x_id930 * r) + y_id931) bits 0) = 49)) | (((((x_id930 ~= 0) & (x_id930 ~= (r - 1))) & (y_id931 ~= 0)) & (y_id931 ~= (r - 1))) & ((Znth ((x_id930 * r) + y_id931) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id932::int. (((0 <= y_id932) & (y_id932 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id932 = 0)) | (y_id932 = (r - 1))) & ((Znth ((i * r) + y_id932) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id932 ~= 0)) & (y_id932 ~= (r - 1))) & ((Znth ((i * r) + y_id932) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (store_char (s + (((i * r) + j) * sizeof(CHAR))) (Znth ((i * r) + j) bits 0))
  ** (CharArray.missing_i s ((i * r) + j) (0::int) n bits)))))"

abbreviation solver_partial_solve_wit_5 :: "bool" where
  "solver_partial_solve_wit_5 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id936::int. (((0 <= y_id936) & (y_id936 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id936 = 0)) | (y_id936 = (r - 1))) & ((Znth ((i * r) + y_id936) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id936 ~= 0)) & (y_id936 ~= (r - 1))) & ((Znth ((i * r) + y_id936) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id937::int. (((0 <= k_id937) & (k_id937 < n)) \<longrightarrow> (((Znth k_id937 bits 0) = 48) | ((Znth k_id937 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id938::int. (\<forall> y_id939::int. (((((0 <= x_id938) & (x_id938 < i)) & (0 <= y_id939)) & (y_id939 < r)) \<longrightarrow> ((((((x_id938 = 0) | (x_id938 = (r - 1))) | (y_id939 = 0)) | (y_id939 = (r - 1))) & ((Znth ((x_id938 * r) + y_id939) bits 0) = 49)) | (((((x_id938 ~= 0) & (x_id938 ~= (r - 1))) & (y_id939 ~= 0)) & (y_id939 ~= (r - 1))) & ((Znth ((x_id938 * r) + y_id939) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id940::int. (((0 <= y_id940) & (y_id940 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id940 = 0)) | (y_id940 = (r - 1))) & ((Znth ((i * r) + y_id940) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id940 ~= 0)) & (y_id940 ~= (r - 1))) & ((Znth ((i * r) + y_id940) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (store_char (s + (((i * r) + j) * sizeof(CHAR))) (Znth ((i * r) + j) bits 0))
  ** (CharArray.missing_i s ((i * r) + j) (0::int) n bits)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "Spec", "INT_MIN", "INT_MAX", "CharArray.full", "Pre", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P004_2008B_square_or_not_goal_Operations 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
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
  and proof_of_solver_safety_wit_21: "solver_safety_wit_21"
  and proof_of_solver_safety_wit_22: "solver_safety_wit_22"
  and proof_of_solver_safety_wit_23: "solver_safety_wit_23"
  and proof_of_solver_safety_wit_24: "solver_safety_wit_24"
  and proof_of_solver_safety_wit_25: "solver_safety_wit_25"
  and proof_of_solver_safety_wit_26: "solver_safety_wit_26"
  and proof_of_solver_safety_wit_27: "solver_safety_wit_27"
  and proof_of_solver_safety_wit_28: "solver_safety_wit_28"
  and proof_of_solver_safety_wit_29: "solver_safety_wit_29"
  and proof_of_solver_safety_wit_30: "solver_safety_wit_30"
  and proof_of_solver_safety_wit_31: "solver_safety_wit_31"
  and proof_of_solver_safety_wit_32: "solver_safety_wit_32"
  and proof_of_solver_safety_wit_33: "solver_safety_wit_33"
  and proof_of_solver_safety_wit_34: "solver_safety_wit_34"
  and proof_of_solver_safety_wit_35: "solver_safety_wit_35"
  and proof_of_solver_safety_wit_36: "solver_safety_wit_36"
  and proof_of_solver_safety_wit_37: "solver_safety_wit_37"
  and proof_of_solver_safety_wit_38: "solver_safety_wit_38"
  and proof_of_solver_safety_wit_39: "solver_safety_wit_39"
  and proof_of_solver_safety_wit_40: "solver_safety_wit_40"
  and proof_of_solver_safety_wit_41: "solver_safety_wit_41"
  and proof_of_solver_safety_wit_42: "solver_safety_wit_42"
  and proof_of_solver_safety_wit_43: "solver_safety_wit_43"
  and proof_of_solver_safety_wit_44: "solver_safety_wit_44"
  and proof_of_solver_safety_wit_45: "solver_safety_wit_45"
  and proof_of_solver_safety_wit_46: "solver_safety_wit_46"
  and proof_of_solver_safety_wit_47: "solver_safety_wit_47"
  and proof_of_solver_safety_wit_48: "solver_safety_wit_48"
  and proof_of_solver_safety_wit_49: "solver_safety_wit_49"
  and proof_of_solver_safety_wit_50: "solver_safety_wit_50"
  and proof_of_solver_safety_wit_51: "solver_safety_wit_51"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_entail_wit_3: "solver_entail_wit_3"
  and proof_of_solver_entail_wit_4: "solver_entail_wit_4"
  and proof_of_solver_entail_wit_5_1: "solver_entail_wit_5_1"
  and proof_of_solver_entail_wit_5_2: "solver_entail_wit_5_2"
  and proof_of_solver_entail_wit_5_3: "solver_entail_wit_5_3"
  and proof_of_solver_entail_wit_5_4: "solver_entail_wit_5_4"
  and proof_of_solver_entail_wit_5_5: "solver_entail_wit_5_5"
  and proof_of_solver_entail_wit_6: "solver_entail_wit_6"
  and proof_of_solver_entail_wit_7_1: "solver_entail_wit_7_1"
  and proof_of_solver_entail_wit_7_2: "solver_entail_wit_7_2"
  and proof_of_solver_entail_wit_7_3: "solver_entail_wit_7_3"
  and proof_of_solver_entail_wit_7_4: "solver_entail_wit_7_4"
  and proof_of_solver_entail_wit_7_5: "solver_entail_wit_7_5"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_return_wit_4: "solver_return_wit_4"
  and proof_of_solver_return_wit_5: "solver_return_wit_5"
  and proof_of_solver_return_wit_6: "solver_return_wit_6"
  and proof_of_solver_return_wit_7: "solver_return_wit_7"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"
  and proof_of_solver_partial_solve_wit_4: "solver_partial_solve_wit_4"
  and proof_of_solver_partial_solve_wit_5: "solver_partial_solve_wit_5"

end
