theory P002_1382A_common_subsequence_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P002_1382A_common_subsequence_lib" "Strategy_string.Stdlib_StringLib" "Strategy_string.string_strategy_goal"
begin

named_theorems P002_1382A_common_subsequence_goal_vc_proofs "Primary VC proofs"

locale P002_1382A_common_subsequence_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id632::int. (((0 <= k_id632) & (k_id632 < m)) \<longrightarrow> ((1 <= (Znth k_id632 right 0)) & ((Znth k_id632 right 0) <= 1000)))) \<longrightarrow>
      (0 <= (sizeof(CHAR) * 1001)) \<longrightarrow>
      ((sizeof(CHAR) * 1001) < INT_MAX) \<longrightarrow>
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # PTR |-> b)
  ** (&(''m'') # INT |-> m)
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.undef_full (&(''seen'') + (0 * sizeof(CHAR))) (sizeof(CHAR) * 1001))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id634::int. (((0 <= k_id634) & (k_id634 < m)) \<longrightarrow> ((1 <= (Znth k_id634 right 0)) & ((Znth k_id634 right 0) <= 1000)))) \<longrightarrow>
      (0 <= (sizeof(CHAR) * 1001)) \<longrightarrow>
      ((sizeof(CHAR) * 1001) < INT_MAX) \<longrightarrow>
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # PTR |-> b)
  ** (&(''m'') # INT |-> m)
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.undef_full (&(''seen'') + (0 * sizeof(CHAR))) (sizeof(CHAR) * 1001))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (retval::int).
      ((retval = (&(''seen'') + (0 * sizeof(CHAR)))) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id636::int. (((0 <= k_id636) & (k_id636 < m)) \<longrightarrow> ((1 <= (Znth k_id636 right 0)) & ((Znth k_id636 right 0) <= 1000)))) \<longrightarrow>
      (0 <= (sizeof(CHAR) * 1001)) \<longrightarrow>
      ((sizeof(CHAR) * 1001) < INT_MAX) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (CharArray.full (&(''seen'') + (0 * sizeof(CHAR))) (sizeof(CHAR) * 1001) (repeat_Z (0::int) (sizeof(CHAR) * 1001) :: (int list)))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # PTR |-> b)
  ** (&(''m'') # INT |-> m)
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id638::int. (((0 <= k_id638) & (k_id638 < m)) \<longrightarrow> ((1 <= (Znth k_id638 right 0)) & ((Znth k_id638 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id640::int. (((0 <= k_id640) & (k_id640 < i)) \<longrightarrow> ((Znth (Znth k_id640 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id641::int. ((((0 <= v_id641) & (v_id641 < 1001)) & ((Znth v_id641 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id642::int. (((0 <= k_id642) & (k_id642 < i)) & ((Znth k_id642 left 0) = v_id641))))) \<longrightarrow>
      ((  (CharArray.full &(''seen'') (1001::int) (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)))
  ** (IntArray.full a n left)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # PTR |-> b)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.full b m right)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id644::int. (((0 <= k_id644) & (k_id644 < m)) \<longrightarrow> ((1 <= (Znth k_id644 right 0)) & ((Znth k_id644 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id646::int. (((0 <= k_id646) & (k_id646 < i)) \<longrightarrow> ((Znth (Znth k_id646 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id647::int. ((((0 <= v_id647) & (v_id647 < 1001)) & ((Znth v_id647 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id648::int. (((0 <= k_id648) & (k_id648 < i)) & ((Znth k_id648 left 0) = v_id647))))) \<longrightarrow>
      ((  (CharArray.full &(''seen'') (1001::int) (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)))
  ** (IntArray.full a n left)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # PTR |-> b)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.full b m right)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id650::int. (((0 <= k_id650) & (k_id650 < m)) \<longrightarrow> ((1 <= (Znth k_id650 right 0)) & ((Znth k_id650 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id652::int. (((0 <= k_id652) & (k_id652 < i)) \<longrightarrow> ((Znth (Znth k_id652 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id653::int. ((((0 <= v_id653) & (v_id653 < 1001)) & ((Znth v_id653 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id654::int. (((0 <= k_id654) & (k_id654 < i)) & ((Znth k_id654 left 0) = v_id653))))) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # PTR |-> b)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id656::int. (((0 <= k_id656) & (k_id656 < m)) \<longrightarrow> ((1 <= (Znth k_id656 right 0)) & ((Znth k_id656 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id658::int. (((0 <= k_id658) & (k_id658 < i)) \<longrightarrow> ((Znth (Znth k_id658 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id659::int. ((((0 <= v_id659) & (v_id659 < 1001)) & ((Znth v_id659 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id660::int. (((0 <= k_id660) & (k_id660 < i)) & ((Znth k_id660 left 0) = v_id659))))) \<longrightarrow>
      ((  (&(''j'') # INT |->_)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # PTR |-> b)
  ** (&(''m'') # INT |-> m)
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (j::int).
      ((j >= m) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id662::int. (((0 <= k_id662) & (k_id662 < m)) \<longrightarrow> ((1 <= (Znth k_id662 right 0)) & ((Znth k_id662 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id664::int. (((0 <= k_id664) & (k_id664 < n)) \<longrightarrow> ((Znth (Znth k_id664 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id665::int. ((((0 <= v_id665) & (v_id665 < 1001)) & ((Znth v_id665 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id666::int. (((0 <= k_id666) & (k_id666 < n)) & ((Znth k_id666 left 0) = v_id665))))) \<longrightarrow>
      (\<forall> k_id667::int. (((0 <= k_id667) & (k_id667 < j)) \<longrightarrow> ((Znth (Znth k_id667 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # PTR |-> b)
  ** (&(''m'') # INT |-> m)
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (j::int).
      ((j < m) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id669::int. (((0 <= k_id669) & (k_id669 < m)) \<longrightarrow> ((1 <= (Znth k_id669 right 0)) & ((Znth k_id669 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id671::int. (((0 <= k_id671) & (k_id671 < n)) \<longrightarrow> ((Znth (Znth k_id671 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id672::int. ((((0 <= v_id672) & (v_id672 < 1001)) & ((Znth v_id672 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id673::int. (((0 <= k_id673) & (k_id673 < n)) & ((Znth k_id673 left 0) = v_id672))))) \<longrightarrow>
      (\<forall> k_id674::int. (((0 <= k_id674) & (k_id674 < j)) \<longrightarrow> ((Znth (Znth k_id674 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((Znth (Znth j right 0) seen_l 0) = 0) \<longrightarrow>
      ((  (CharArray.full &(''seen'') (1001::int) seen_l)
  ** (IntArray.full b m right)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # PTR |-> b)
  ** (&(''m'') # INT |-> m)
  ** (&(''j'') # INT |-> j)
  ** (IntArray.full a n left)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (j::int).
      ((j < m) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id676::int. (((0 <= k_id676) & (k_id676 < m)) \<longrightarrow> ((1 <= (Znth k_id676 right 0)) & ((Znth k_id676 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id678::int. (((0 <= k_id678) & (k_id678 < n)) \<longrightarrow> ((Znth (Znth k_id678 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id679::int. ((((0 <= v_id679) & (v_id679 < 1001)) & ((Znth v_id679 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id680::int. (((0 <= k_id680) & (k_id680 < n)) & ((Znth k_id680 left 0) = v_id679))))) \<longrightarrow>
      (\<forall> k_id681::int. (((0 <= k_id681) & (k_id681 < j)) \<longrightarrow> ((Znth (Znth k_id681 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((Znth (Znth j right 0) seen_l 0) = 0) \<longrightarrow>
      ((  (CharArray.full &(''seen'') (1001::int) seen_l)
  ** (IntArray.full b m right)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # PTR |-> b)
  ** (&(''m'') # INT |-> m)
  ** (&(''j'') # INT |-> j)
  ** (IntArray.full a n left)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i left 0)) & ((Znth i left 0) <= 1000)))) \<longrightarrow>
      (\<forall> i_id683::int. (((0 <= i_id683) & (i_id683 < m)) \<longrightarrow> ((1 <= (Znth i_id683 right 0)) & ((Znth i_id683 right 0) <= 1000)))) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      ((  (CharArray.undef_full &(''seen'') (1001::int))
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id685::int. (((0 <= k_id685) & (k_id685 < m)) \<longrightarrow> ((1 <= (Znth k_id685 right 0)) & ((Znth k_id685 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (sizeof(CHAR) * 1001))\<rceil>\<^sub>p &&
  \<lceil>((sizeof(CHAR) * 1001) < INT_MAX)\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.undef_full (&(''seen'') + (0 * sizeof(CHAR))) (sizeof(CHAR) * 1001))))))) \<or>
(
(\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (\<forall> i_id686::int. (((0 <= i_id686) & (i_id686 < n)) \<longrightarrow> ((1 <= (Znth i_id686 left 0)) & ((Znth i_id686 left 0) <= 1000)))) \<longrightarrow>
      (\<forall> i_id687::int. (((0 <= i_id687) & (i_id687 < m)) \<longrightarrow> ((1 <= (Znth i_id687 right 0)) & ((Znth i_id687 right 0) <= 1000)))) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      ((  (CharArray.undef_full &(''seen'') (1001::int))) |-- (  (CharArray.undef_full (&(''seen'') + (0 * sizeof(CHAR))) (sizeof(CHAR) * 1001)))))))"

abbreviation solver_entail_wit_1_split_goal_spatial :: "bool" where
  "solver_entail_wit_1_split_goal_spatial \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i left 0)) & ((Znth i left 0) <= 1000)))) \<longrightarrow>
      (\<forall> i_id689::int. (((0 <= i_id689) & (i_id689 < m)) \<longrightarrow> ((1 <= (Znth i_id689 right 0)) & ((Znth i_id689 right 0) <= 1000)))) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      ((  (CharArray.undef_full &(''seen'') (1001::int))) |-- (  (CharArray.undef_full (&(''seen'') + (0 * sizeof(CHAR))) (sizeof(CHAR) * 1001))))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (retval::int).
      ((retval = (&(''seen'') + (0 * sizeof(CHAR)))) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id691::int. (((0 <= k_id691) & (k_id691 < m)) \<longrightarrow> ((1 <= (Znth k_id691 right 0)) & ((Znth k_id691 right 0) <= 1000)))) \<longrightarrow>
      (0 <= (sizeof(CHAR) * 1001)) \<longrightarrow>
      ((sizeof(CHAR) * 1001) < INT_MAX) \<longrightarrow>
      ((  (CharArray.full (&(''seen'') + (0 * sizeof(CHAR))) (sizeof(CHAR) * 1001) (repeat_Z (0::int) (sizeof(CHAR) * 1001) :: (int list)))
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)) |-- (  EX seen_l::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id692::int. (((0 <= k_id692) & (k_id692 < n)) \<longrightarrow> ((1 <= (Znth k_id692 left 0)) & ((Znth k_id692 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id693::int. (((0 <= k_id693) & (k_id693 < m)) \<longrightarrow> ((1 <= (Znth k_id693 right 0)) & ((Znth k_id693 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id695::int. (((0 <= k_id695) & (k_id695 < 0)) \<longrightarrow> ((Znth (Znth k_id695 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id696::int. ((((0 <= v_id696) & (v_id696 < 1001)) & ((Znth v_id696 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id697::int. (((0 <= k_id697) & (k_id697 < 0)) & ((Znth k_id697 left 0) = v_id696)))))\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)))))) \<or>
(
(\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (retval::int).
      ((retval = (&(''seen'') + (0 * sizeof(CHAR)))) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k_id698::int. (((0 <= k_id698) & (k_id698 < n)) \<longrightarrow> ((1 <= (Znth k_id698 left 0)) & ((Znth k_id698 left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id699::int. (((0 <= k_id699) & (k_id699 < m)) \<longrightarrow> ((1 <= (Znth k_id699 right 0)) & ((Znth k_id699 right 0) <= 1000)))) \<longrightarrow>
      (0 <= (sizeof(CHAR) * 1001)) \<longrightarrow>
      ((sizeof(CHAR) * 1001) < INT_MAX) \<longrightarrow>
      ((  (CharArray.full (&(''seen'') + (0 * sizeof(CHAR))) (sizeof(CHAR) * 1001) (repeat_Z (0::int) (sizeof(CHAR) * 1001) :: (int list)))) |-- (  EX seen_l::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id700::int. (((0 <= k_id700) & (k_id700 < n)) \<longrightarrow> ((1 <= (Znth k_id700 left 0)) & ((Znth k_id700 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id701::int. (((0 <= k_id701) & (k_id701 < m)) \<longrightarrow> ((1 <= (Znth k_id701 right 0)) & ((Znth k_id701 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id702::int. (((0 <= v_id702) & (v_id702 < 1001)) \<longrightarrow> (((Znth v_id702 seen_l 0) = 0) | ((Znth v_id702 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id703::int. (((0 <= k_id703) & (k_id703 < 0)) \<longrightarrow> ((Znth (Znth k_id703 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id704::int. ((((0 <= v_id704) & (v_id704 < 1001)) & ((Znth v_id704 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id705::int. (((0 <= k_id705) & (k_id705 < 0)) & ((Znth k_id705 left 0) = v_id704)))))\<rceil>\<^sub>p
  &&  (CharArray.full &(''seen'') (1001::int) seen_l))))))"

abbreviation solver_entail_wit_3 :: "bool" where
  "solver_entail_wit_3 \<equiv>
    (
(\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id707::int. (((0 <= k_id707) & (k_id707 < m)) \<longrightarrow> ((1 <= (Znth k_id707 right 0)) & ((Znth k_id707 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id709::int. (((0 <= k_id709) & (k_id709 < i)) \<longrightarrow> ((Znth (Znth k_id709 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id710::int. ((((0 <= v_id710) & (v_id710 < 1001)) & ((Znth v_id710 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id711::int. (((0 <= k_id711) & (k_id711 < i)) & ((Znth k_id711 left 0) = v_id710))))) \<longrightarrow>
      ((  (CharArray.full &(''seen'') (1001::int) (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)))
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)) |-- (  EX seen_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id712::int. (((0 <= k_id712) & (k_id712 < n)) \<longrightarrow> ((1 <= (Znth k_id712 left 0)) & ((Znth k_id712 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id713::int. (((0 <= k_id713) & (k_id713 < m)) \<longrightarrow> ((1 <= (Znth k_id713 right 0)) & ((Znth k_id713 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l_2) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id714::int. (((0 <= v_id714) & (v_id714 < 1001)) \<longrightarrow> (((Znth v_id714 seen_l_2 0) = 0) | ((Znth v_id714 seen_l_2 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id715::int. (((0 <= k_id715) & (k_id715 < (i + 1))) \<longrightarrow> ((Znth (Znth k_id715 left 0) seen_l_2 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id716::int. ((((0 <= v_id716) & (v_id716 < 1001)) & ((Znth v_id716 seen_l_2 0) = 1)) \<longrightarrow> (\<exists> k_id717::int. (((0 <= k_id717) & (k_id717 < (i + 1))) & ((Znth k_id717 left 0) = v_id716)))))\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l_2)))))) \<or>
(
(\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k_id718::int. (((0 <= k_id718) & (k_id718 < n)) \<longrightarrow> ((1 <= (Znth k_id718 left 0)) & ((Znth k_id718 left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id719::int. (((0 <= k_id719) & (k_id719 < m)) \<longrightarrow> ((1 <= (Znth k_id719 right 0)) & ((Znth k_id719 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v_id720::int. (((0 <= v_id720) & (v_id720 < 1001)) \<longrightarrow> (((Znth v_id720 seen_l 0) = 0) | ((Znth v_id720 seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id721::int. (((0 <= k_id721) & (k_id721 < i)) \<longrightarrow> ((Znth (Znth k_id721 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id722::int. ((((0 <= v_id722) & (v_id722 < 1001)) & ((Znth v_id722 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id723::int. (((0 <= k_id723) & (k_id723 < i)) & ((Znth k_id723 left 0) = v_id722))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> v_id724::int. ((((0 <= v_id724) & (v_id724 < 1001)) & ((Znth v_id724 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1)) \<longrightarrow> (\<exists> k_id725::int. (((0 <= k_id725) & (k_id725 < (i + 1))) & ((Znth k_id725 left 0) = v_id724)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id726::int. (((0 <= k_id726) & (k_id726 < (i + 1))) \<longrightarrow> ((Znth (Znth k_id726 left 0) (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id727::int. (((0 <= v_id727) & (v_id727 < 1001)) \<longrightarrow> (((Znth v_id727 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 0) | ((Znth v_id727 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list))) = 1001)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_split_goal_1 :: "bool" where
  "solver_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id729::int. (((0 <= k_id729) & (k_id729 < m)) \<longrightarrow> ((1 <= (Znth k_id729 right 0)) & ((Znth k_id729 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id731::int. (((0 <= k_id731) & (k_id731 < i)) \<longrightarrow> ((Znth (Znth k_id731 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id732::int. ((((0 <= v_id732) & (v_id732 < 1001)) & ((Znth v_id732 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id733::int. (((0 <= k_id733) & (k_id733 < i)) & ((Znth k_id733 left 0) = v_id732))))) \<longrightarrow>
      (\<forall> v_id734::int. ((((0 <= v_id734) & (v_id734 < 1001)) & ((Znth v_id734 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1)) \<longrightarrow> (\<exists> k_id735::int. (((0 <= k_id735) & (k_id735 < (i + 1))) & ((Znth k_id735 left 0) = v_id734)))))))"

abbreviation solver_entail_wit_3_split_goal_2 :: "bool" where
  "solver_entail_wit_3_split_goal_2 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id737::int. (((0 <= k_id737) & (k_id737 < m)) \<longrightarrow> ((1 <= (Znth k_id737 right 0)) & ((Znth k_id737 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id739::int. (((0 <= k_id739) & (k_id739 < i)) \<longrightarrow> ((Znth (Znth k_id739 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id740::int. ((((0 <= v_id740) & (v_id740 < 1001)) & ((Znth v_id740 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id741::int. (((0 <= k_id741) & (k_id741 < i)) & ((Znth k_id741 left 0) = v_id740))))) \<longrightarrow>
      (\<forall> k_id742::int. (((0 <= k_id742) & (k_id742 < (i + 1))) \<longrightarrow> ((Znth (Znth k_id742 left 0) (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1)))))"

abbreviation solver_entail_wit_3_split_goal_3 :: "bool" where
  "solver_entail_wit_3_split_goal_3 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id744::int. (((0 <= k_id744) & (k_id744 < m)) \<longrightarrow> ((1 <= (Znth k_id744 right 0)) & ((Znth k_id744 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id746::int. (((0 <= k_id746) & (k_id746 < i)) \<longrightarrow> ((Znth (Znth k_id746 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id747::int. ((((0 <= v_id747) & (v_id747 < 1001)) & ((Znth v_id747 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id748::int. (((0 <= k_id748) & (k_id748 < i)) & ((Znth k_id748 left 0) = v_id747))))) \<longrightarrow>
      (\<forall> v_id749::int. (((0 <= v_id749) & (v_id749 < 1001)) \<longrightarrow> (((Znth v_id749 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 0) | ((Znth v_id749 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1))))))"

abbreviation solver_entail_wit_3_split_goal_4 :: "bool" where
  "solver_entail_wit_3_split_goal_4 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id751::int. (((0 <= k_id751) & (k_id751 < m)) \<longrightarrow> ((1 <= (Znth k_id751 right 0)) & ((Znth k_id751 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id753::int. (((0 <= k_id753) & (k_id753 < i)) \<longrightarrow> ((Znth (Znth k_id753 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id754::int. ((((0 <= v_id754) & (v_id754 < 1001)) & ((Znth v_id754 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id755::int. (((0 <= k_id755) & (k_id755 < i)) & ((Znth k_id755 left 0) = v_id754))))) \<longrightarrow>
      ((Zlength (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list))) = 1001)))"

abbreviation solver_entail_wit_4 :: "bool" where
  "solver_entail_wit_4 \<equiv>
    (
(\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id757::int. (((0 <= k_id757) & (k_id757 < m)) \<longrightarrow> ((1 <= (Znth k_id757 right 0)) & ((Znth k_id757 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id759::int. (((0 <= k_id759) & (k_id759 < i)) \<longrightarrow> ((Znth (Znth k_id759 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id760::int. ((((0 <= v_id760) & (v_id760 < 1001)) & ((Znth v_id760 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id761::int. (((0 <= k_id761) & (k_id761 < i)) & ((Znth k_id761 left 0) = v_id760))))) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)) |-- (  EX seen_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id762::int. (((0 <= k_id762) & (k_id762 < n)) \<longrightarrow> ((1 <= (Znth k_id762 left 0)) & ((Znth k_id762 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id763::int. (((0 <= k_id763) & (k_id763 < m)) \<longrightarrow> ((1 <= (Znth k_id763 right 0)) & ((Znth k_id763 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= m)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l_2) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id764::int. (((0 <= v_id764) & (v_id764 < 1001)) \<longrightarrow> (((Znth v_id764 seen_l_2 0) = 0) | ((Znth v_id764 seen_l_2 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id765::int. (((0 <= k_id765) & (k_id765 < n)) \<longrightarrow> ((Znth (Znth k_id765 left 0) seen_l_2 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id766::int. ((((0 <= v_id766) & (v_id766 < 1001)) & ((Znth v_id766 seen_l_2 0) = 1)) \<longrightarrow> (\<exists> k_id767::int. (((0 <= k_id767) & (k_id767 < n)) & ((Znth k_id767 left 0) = v_id766)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id768::int. (((0 <= k_id768) & (k_id768 < 0)) \<longrightarrow> ((Znth (Znth k_id768 right 0) seen_l_2 0) = 0)))\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l_2)))))) \<or>
(
(\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (seen_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k_id769::int. (((0 <= k_id769) & (k_id769 < n)) \<longrightarrow> ((1 <= (Znth k_id769 left 0)) & ((Znth k_id769 left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id770::int. (((0 <= k_id770) & (k_id770 < m)) \<longrightarrow> ((1 <= (Znth k_id770 right 0)) & ((Znth k_id770 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v_id771::int. (((0 <= v_id771) & (v_id771 < 1001)) \<longrightarrow> (((Znth v_id771 seen_l 0) = 0) | ((Znth v_id771 seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id772::int. (((0 <= k_id772) & (k_id772 < i)) \<longrightarrow> ((Znth (Znth k_id772 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id773::int. ((((0 <= v_id773) & (v_id773 < 1001)) & ((Znth v_id773 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id774::int. (((0 <= k_id774) & (k_id774 < i)) & ((Znth k_id774 left 0) = v_id773))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id775::int. (((0 <= k_id775) & (k_id775 < 0)) \<longrightarrow> ((Znth (Znth k_id775 right 0) seen_l 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id776::int. ((((0 <= v_id776) & (v_id776 < 1001)) & ((Znth v_id776 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id777::int. (((0 <= k_id777) & (k_id777 < n)) & ((Znth k_id777 left 0) = v_id776)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id778::int. (((0 <= k_id778) & (k_id778 < n)) \<longrightarrow> ((Znth (Znth k_id778 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_split_goal_1 :: "bool" where
  "solver_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (seen_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id780::int. (((0 <= k_id780) & (k_id780 < m)) \<longrightarrow> ((1 <= (Znth k_id780 right 0)) & ((Znth k_id780 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id782::int. (((0 <= k_id782) & (k_id782 < i)) \<longrightarrow> ((Znth (Znth k_id782 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id783::int. ((((0 <= v_id783) & (v_id783 < 1001)) & ((Znth v_id783 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id784::int. (((0 <= k_id784) & (k_id784 < i)) & ((Znth k_id784 left 0) = v_id783))))) \<longrightarrow>
      (\<forall> k_id785::int. (((0 <= k_id785) & (k_id785 < 0)) \<longrightarrow> ((Znth (Znth k_id785 right 0) seen_l 0) = 0)))))"

abbreviation solver_entail_wit_4_split_goal_2 :: "bool" where
  "solver_entail_wit_4_split_goal_2 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (seen_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id787::int. (((0 <= k_id787) & (k_id787 < m)) \<longrightarrow> ((1 <= (Znth k_id787 right 0)) & ((Znth k_id787 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id789::int. (((0 <= k_id789) & (k_id789 < i)) \<longrightarrow> ((Znth (Znth k_id789 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id790::int. ((((0 <= v_id790) & (v_id790 < 1001)) & ((Znth v_id790 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id791::int. (((0 <= k_id791) & (k_id791 < i)) & ((Znth k_id791 left 0) = v_id790))))) \<longrightarrow>
      (\<forall> v_id792::int. ((((0 <= v_id792) & (v_id792 < 1001)) & ((Znth v_id792 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id793::int. (((0 <= k_id793) & (k_id793 < n)) & ((Znth k_id793 left 0) = v_id792)))))))"

abbreviation solver_entail_wit_4_split_goal_3 :: "bool" where
  "solver_entail_wit_4_split_goal_3 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (seen_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id795::int. (((0 <= k_id795) & (k_id795 < m)) \<longrightarrow> ((1 <= (Znth k_id795 right 0)) & ((Znth k_id795 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id797::int. (((0 <= k_id797) & (k_id797 < i)) \<longrightarrow> ((Znth (Znth k_id797 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id798::int. ((((0 <= v_id798) & (v_id798 < 1001)) & ((Znth v_id798 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id799::int. (((0 <= k_id799) & (k_id799 < i)) & ((Znth k_id799 left 0) = v_id798))))) \<longrightarrow>
      (\<forall> k_id800::int. (((0 <= k_id800) & (k_id800 < n)) \<longrightarrow> ((Znth (Znth k_id800 left 0) seen_l 0) = 1)))))"

abbreviation solver_entail_wit_5 :: "bool" where
  "solver_entail_wit_5 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (j::int).
      ((j < m) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id802::int. (((0 <= k_id802) & (k_id802 < m)) \<longrightarrow> ((1 <= (Znth k_id802 right 0)) & ((Znth k_id802 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id804::int. (((0 <= k_id804) & (k_id804 < n)) \<longrightarrow> ((Znth (Znth k_id804 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id805::int. ((((0 <= v_id805) & (v_id805 < 1001)) & ((Znth v_id805 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id806::int. (((0 <= k_id806) & (k_id806 < n)) & ((Znth k_id806 left 0) = v_id805))))) \<longrightarrow>
      (\<forall> k_id807::int. (((0 <= k_id807) & (k_id807 < j)) \<longrightarrow> ((Znth (Znth k_id807 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((Znth (Znth j right 0) seen_l 0) = 0) \<longrightarrow>
      ((  (CharArray.full &(''seen'') (1001::int) seen_l)
  ** (IntArray.full b m right)
  ** (IntArray.full a n left)) |-- (  EX seen_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id808::int. (((0 <= k_id808) & (k_id808 < n)) \<longrightarrow> ((1 <= (Znth k_id808 left 0)) & ((Znth k_id808 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id809::int. (((0 <= k_id809) & (k_id809 < m)) \<longrightarrow> ((1 <= (Znth k_id809 right 0)) & ((Znth k_id809 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= m)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l_2) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id810::int. (((0 <= v_id810) & (v_id810 < 1001)) \<longrightarrow> (((Znth v_id810 seen_l_2 0) = 0) | ((Znth v_id810 seen_l_2 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id811::int. (((0 <= k_id811) & (k_id811 < n)) \<longrightarrow> ((Znth (Znth k_id811 left 0) seen_l_2 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id812::int. ((((0 <= v_id812) & (v_id812 < 1001)) & ((Znth v_id812 seen_l_2 0) = 1)) \<longrightarrow> (\<exists> k_id813::int. (((0 <= k_id813) & (k_id813 < n)) & ((Znth k_id813 left 0) = v_id812)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id814::int. (((0 <= k_id814) & (k_id814 < (j + 1))) \<longrightarrow> ((Znth (Znth k_id814 right 0) seen_l_2 0) = 0)))\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l_2)))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (j::int).
      ((j >= m) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id816::int. (((0 <= k_id816) & (k_id816 < m)) \<longrightarrow> ((1 <= (Znth k_id816 right 0)) & ((Znth k_id816 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id818::int. (((0 <= k_id818) & (k_id818 < n)) \<longrightarrow> ((Znth (Znth k_id818 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id819::int. ((((0 <= v_id819) & (v_id819 < 1001)) & ((Znth v_id819 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id820::int. (((0 <= k_id820) & (k_id820 < n)) & ((Znth k_id820 left 0) = v_id819))))) \<longrightarrow>
      (\<forall> k_id821::int. (((0 <= k_id821) & (k_id821 < j)) \<longrightarrow> ((Znth (Znth k_id821 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (IntArray.full b m right)) |-- (  (EX out::((int list) option).
  \<lceil>(Spec left right out)\<rceil>\<^sub>p &&
  \<lceil>(out = (None :: ((int list) option)))\<rceil>\<^sub>p &&
  \<lceil>((0::int) = 0)\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right))
  ||
  (EX out_2::((int list) option).
  \<lceil>(Spec left right out_2)\<rceil>\<^sub>p &&
  \<lceil>(out_2 = (Some ((0::int) # ([] :: int list)) :: ((int list) option)))\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right))))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (j::int).
      ((j < m) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id823::int. (((0 <= k_id823) & (k_id823 < m)) \<longrightarrow> ((1 <= (Znth k_id823 right 0)) & ((Znth k_id823 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id825::int. (((0 <= k_id825) & (k_id825 < n)) \<longrightarrow> ((Znth (Znth k_id825 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id826::int. ((((0 <= v_id826) & (v_id826 < 1001)) & ((Znth v_id826 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id827::int. (((0 <= k_id827) & (k_id827 < n)) & ((Znth k_id827 left 0) = v_id826))))) \<longrightarrow>
      (\<forall> k_id828::int. (((0 <= k_id828) & (k_id828 < j)) \<longrightarrow> ((Znth (Znth k_id828 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((Znth (Znth j right 0) seen_l 0) ~= 0) \<longrightarrow>
      ((  (IntArray.full b m right)
  ** (IntArray.full a n left)) |-- (  (EX out::((int list) option).
  \<lceil>(Spec left right out)\<rceil>\<^sub>p &&
  \<lceil>(out = (None :: ((int list) option)))\<rceil>\<^sub>p &&
  \<lceil>((Znth j right 0) = 0)\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right))
  ||
  (EX out_2::((int list) option).
  \<lceil>(Spec left right out_2)\<rceil>\<^sub>p &&
  \<lceil>(out_2 = (Some ((Znth j right 0) # ([] :: int list)) :: ((int list) option)))\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right))))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id830::int. (((0 <= k_id830) & (k_id830 < m)) \<longrightarrow> ((1 <= (Znth k_id830 right 0)) & ((Znth k_id830 right 0) <= 1000)))) \<longrightarrow>
      (0 <= (sizeof(CHAR) * 1001)) \<longrightarrow>
      ((sizeof(CHAR) * 1001) < INT_MAX) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.undef_full (&(''seen'') + (0 * sizeof(CHAR))) (sizeof(CHAR) * 1001))) |-- (  \<lceil>(0 <= (sizeof(CHAR) * 1001))\<rceil>\<^sub>p &&
  \<lceil>((sizeof(CHAR) * 1001) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 127)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id831::int. (((0 <= k_id831) & (k_id831 < n)) \<longrightarrow> ((1 <= (Znth k_id831 left 0)) & ((Znth k_id831 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id832::int. (((0 <= k_id832) & (k_id832 < m)) \<longrightarrow> ((1 <= (Znth k_id832 right 0)) & ((Znth k_id832 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (sizeof(CHAR) * 1001))\<rceil>\<^sub>p &&
  \<lceil>((sizeof(CHAR) * 1001) < INT_MAX)\<rceil>\<^sub>p
  &&  (CharArray.undef_full (&(''seen'') + (0 * sizeof(CHAR))) (sizeof(CHAR) * 1001))
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id834::int. (((0 <= k_id834) & (k_id834 < m)) \<longrightarrow> ((1 <= (Znth k_id834 right 0)) & ((Znth k_id834 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id836::int. (((0 <= k_id836) & (k_id836 < i)) \<longrightarrow> ((Znth (Znth k_id836 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id837::int. ((((0 <= v_id837) & (v_id837 < 1001)) & ((Znth v_id837 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id838::int. (((0 <= k_id838) & (k_id838 < i)) & ((Znth k_id838 left 0) = v_id837))))) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id839::int. (((0 <= k_id839) & (k_id839 < n)) \<longrightarrow> ((1 <= (Znth k_id839 left 0)) & ((Znth k_id839 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id840::int. (((0 <= k_id840) & (k_id840 < m)) \<longrightarrow> ((1 <= (Znth k_id840 right 0)) & ((Znth k_id840 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id841::int. (((0 <= v_id841) & (v_id841 < 1001)) \<longrightarrow> (((Znth v_id841 seen_l 0) = 0) | ((Znth v_id841 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id842::int. (((0 <= k_id842) & (k_id842 < i)) \<longrightarrow> ((Znth (Znth k_id842 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id843::int. ((((0 <= v_id843) & (v_id843 < 1001)) & ((Znth v_id843 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id844::int. (((0 <= k_id844) & (k_id844 < i)) & ((Znth k_id844 left 0) = v_id843)))))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i left 0))
  ** (IntArray.missing_i a i (0::int) n left)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id846::int. (((0 <= k_id846) & (k_id846 < m)) \<longrightarrow> ((1 <= (Znth k_id846 right 0)) & ((Znth k_id846 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id848::int. (((0 <= k_id848) & (k_id848 < i)) \<longrightarrow> ((Znth (Znth k_id848 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id849::int. ((((0 <= v_id849) & (v_id849 < 1001)) & ((Znth v_id849 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id850::int. (((0 <= k_id850) & (k_id850 < i)) & ((Znth k_id850 left 0) = v_id849))))) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id851::int. (((0 <= k_id851) & (k_id851 < n)) \<longrightarrow> ((1 <= (Znth k_id851 left 0)) & ((Znth k_id851 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id852::int. (((0 <= k_id852) & (k_id852 < m)) \<longrightarrow> ((1 <= (Znth k_id852 right 0)) & ((Znth k_id852 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id853::int. (((0 <= v_id853) & (v_id853 < 1001)) \<longrightarrow> (((Znth v_id853 seen_l 0) = 0) | ((Znth v_id853 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id854::int. (((0 <= k_id854) & (k_id854 < i)) \<longrightarrow> ((Znth (Znth k_id854 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id855::int. ((((0 <= v_id855) & (v_id855 < 1001)) & ((Znth v_id855 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id856::int. (((0 <= k_id856) & (k_id856 < i)) & ((Znth k_id856 left 0) = v_id855)))))\<rceil>\<^sub>p
  &&  (undef_store_char (&(''seen'') + ((Znth i left 0) * sizeof(CHAR))))
  ** (CharArray.missing_i &(''seen'') (Znth i left 0) (0::int) (1001::int) seen_l)
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (j::int).
      ((j < m) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id858::int. (((0 <= k_id858) & (k_id858 < m)) \<longrightarrow> ((1 <= (Znth k_id858 right 0)) & ((Znth k_id858 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id860::int. (((0 <= k_id860) & (k_id860 < n)) \<longrightarrow> ((Znth (Znth k_id860 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id861::int. ((((0 <= v_id861) & (v_id861 < 1001)) & ((Znth v_id861 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id862::int. (((0 <= k_id862) & (k_id862 < n)) & ((Znth k_id862 left 0) = v_id861))))) \<longrightarrow>
      (\<forall> k_id863::int. (((0 <= k_id863) & (k_id863 < j)) \<longrightarrow> ((Znth (Znth k_id863 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)) |-- (  \<lceil>(j < m)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id864::int. (((0 <= k_id864) & (k_id864 < n)) \<longrightarrow> ((1 <= (Znth k_id864 left 0)) & ((Znth k_id864 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id865::int. (((0 <= k_id865) & (k_id865 < m)) \<longrightarrow> ((1 <= (Znth k_id865 right 0)) & ((Znth k_id865 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= m)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id866::int. (((0 <= v_id866) & (v_id866 < 1001)) \<longrightarrow> (((Znth v_id866 seen_l 0) = 0) | ((Znth v_id866 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id867::int. (((0 <= k_id867) & (k_id867 < n)) \<longrightarrow> ((Znth (Znth k_id867 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id868::int. ((((0 <= v_id868) & (v_id868 < 1001)) & ((Znth v_id868 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id869::int. (((0 <= k_id869) & (k_id869 < n)) & ((Znth k_id869 left 0) = v_id868)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id870::int. (((0 <= k_id870) & (k_id870 < j)) \<longrightarrow> ((Znth (Znth k_id870 right 0) seen_l 0) = 0)))\<rceil>\<^sub>p
  &&  ((b + (j * sizeof(INT))) # INT |-> (Znth j right 0))
  ** (IntArray.missing_i b j (0::int) m right)
  ** (IntArray.full a n left)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)))))"

abbreviation solver_partial_solve_wit_5 :: "bool" where
  "solver_partial_solve_wit_5 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (j::int).
      ((j < m) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id872::int. (((0 <= k_id872) & (k_id872 < m)) \<longrightarrow> ((1 <= (Znth k_id872 right 0)) & ((Znth k_id872 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id874::int. (((0 <= k_id874) & (k_id874 < n)) \<longrightarrow> ((Znth (Znth k_id874 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id875::int. ((((0 <= v_id875) & (v_id875 < 1001)) & ((Znth v_id875 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id876::int. (((0 <= k_id876) & (k_id876 < n)) & ((Znth k_id876 left 0) = v_id875))))) \<longrightarrow>
      (\<forall> k_id877::int. (((0 <= k_id877) & (k_id877 < j)) \<longrightarrow> ((Znth (Znth k_id877 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((  (IntArray.full b m right)
  ** (IntArray.full a n left)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)) |-- (  \<lceil>(j < m)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id878::int. (((0 <= k_id878) & (k_id878 < n)) \<longrightarrow> ((1 <= (Znth k_id878 left 0)) & ((Znth k_id878 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id879::int. (((0 <= k_id879) & (k_id879 < m)) \<longrightarrow> ((1 <= (Znth k_id879 right 0)) & ((Znth k_id879 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= m)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id880::int. (((0 <= v_id880) & (v_id880 < 1001)) \<longrightarrow> (((Znth v_id880 seen_l 0) = 0) | ((Znth v_id880 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id881::int. (((0 <= k_id881) & (k_id881 < n)) \<longrightarrow> ((Znth (Znth k_id881 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id882::int. ((((0 <= v_id882) & (v_id882 < 1001)) & ((Znth v_id882 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id883::int. (((0 <= k_id883) & (k_id883 < n)) & ((Znth k_id883 left 0) = v_id882)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id884::int. (((0 <= k_id884) & (k_id884 < j)) \<longrightarrow> ((Znth (Znth k_id884 right 0) seen_l 0) = 0)))\<rceil>\<^sub>p
  &&  (store_char (&(''seen'') + ((Znth j right 0) * sizeof(CHAR))) (Znth (Znth j right 0) seen_l 0))
  ** (CharArray.missing_i &(''seen'') (Znth j right 0) (0::int) (1001::int) seen_l)
  ** (IntArray.full b m right)
  ** (IntArray.full a n left)))))"

abbreviation solver_partial_solve_wit_6 :: "bool" where
  "solver_partial_solve_wit_6 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (seen_l::(int list)) (j::int).
      ((j < m) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id886::int. (((0 <= k_id886) & (k_id886 < m)) \<longrightarrow> ((1 <= (Znth k_id886 right 0)) & ((Znth k_id886 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id888::int. (((0 <= k_id888) & (k_id888 < n)) \<longrightarrow> ((Znth (Znth k_id888 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id889::int. ((((0 <= v_id889) & (v_id889 < 1001)) & ((Znth v_id889 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id890::int. (((0 <= k_id890) & (k_id890 < n)) & ((Znth k_id890 left 0) = v_id889))))) \<longrightarrow>
      (\<forall> k_id891::int. (((0 <= k_id891) & (k_id891 < j)) \<longrightarrow> ((Znth (Znth k_id891 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((Znth (Znth j right 0) seen_l 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full &(''seen'') (1001::int) seen_l)
  ** (IntArray.full b m right)
  ** (IntArray.full a n left)) |-- (  \<lceil>(j < m)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id892::int. (((0 <= k_id892) & (k_id892 < n)) \<longrightarrow> ((1 <= (Znth k_id892 left 0)) & ((Znth k_id892 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id893::int. (((0 <= k_id893) & (k_id893 < m)) \<longrightarrow> ((1 <= (Znth k_id893 right 0)) & ((Znth k_id893 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= m)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id894::int. (((0 <= v_id894) & (v_id894 < 1001)) \<longrightarrow> (((Znth v_id894 seen_l 0) = 0) | ((Znth v_id894 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id895::int. (((0 <= k_id895) & (k_id895 < n)) \<longrightarrow> ((Znth (Znth k_id895 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id896::int. ((((0 <= v_id896) & (v_id896 < 1001)) & ((Znth v_id896 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id897::int. (((0 <= k_id897) & (k_id897 < n)) & ((Znth k_id897 left 0) = v_id896)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id898::int. (((0 <= k_id898) & (k_id898 < j)) \<longrightarrow> ((Znth (Znth k_id898 right 0) seen_l 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>((Znth (Znth j right 0) seen_l 0) ~= 0)\<rceil>\<^sub>p
  &&  ((b + (j * sizeof(INT))) # INT |-> (Znth j right 0))
  ** (IntArray.missing_i b j (0::int) m right)
  ** (CharArray.full &(''seen'') (1001::int) seen_l)
  ** (IntArray.full a n left)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "IntArray.missing_i", "Some", "None", "Spec", "replace_Znth", "repeat_Z", "CharArray.undef_full", "IntArray.full", "INT_MAX", "Zlength", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P002_1382A_common_subsequence_goal_Operations  + string_strategy_goal.string_Strategy_Correct 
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
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_entail_wit_3: "solver_entail_wit_3"
  and proof_of_solver_entail_wit_4: "solver_entail_wit_4"
  and proof_of_solver_entail_wit_5: "solver_entail_wit_5"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"
  and proof_of_solver_partial_solve_wit_4: "solver_partial_solve_wit_4"
  and proof_of_solver_partial_solve_wit_5: "solver_partial_solve_wit_5"
  and proof_of_solver_partial_solve_wit_6: "solver_partial_solve_wit_6"

end
