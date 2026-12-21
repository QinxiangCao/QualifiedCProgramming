theory P002_1382A_common_subsequence_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P002_1382A_common_subsequence_lib" "Strategy_string.Stdlib_StringLib" "Strategy_string.string_strategy_goal" "P002_1382A_common_subsequence_c_program"
begin

named_theorems P002_1382A_common_subsequence_goal_vc_proofs "Primary VC proofs"

locale P002_1382A_common_subsequence_goal_Operations = QCP32BE_Operations  + CEnv P002_1382A_common_subsequence_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> P002_1382A_common_subsequence_c_program.ProgramCEnv"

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
      (\<forall> k_id693::int. (((0 <= k_id693) & (k_id693 < m)) \<longrightarrow> ((1 <= (Znth k_id693 right 0)) & ((Znth k_id693 right 0) <= 1000)))) \<longrightarrow>
      (0 <= ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001)) \<longrightarrow>
      (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.undef_full ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> k_id695::int. (((0 <= k_id695) & (k_id695 < m)) \<longrightarrow> ((1 <= (Znth k_id695 right 0)) & ((Znth k_id695 right 0) <= 1000)))) \<longrightarrow>
      (0 <= ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001)) \<longrightarrow>
      (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.undef_full ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (retval::int).
      ((retval = ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id697::int. (((0 <= k_id697) & (k_id697 < m)) \<longrightarrow> ((1 <= (Znth k_id697 right 0)) & ((Znth k_id697 right 0) <= 1000)))) \<longrightarrow>
      (0 <= ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001)) \<longrightarrow>
      (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (CharArray.full ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) (repeat_Z (0::int) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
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
      (\<forall> k_id699::int. (((0 <= k_id699) & (k_id699 < m)) \<longrightarrow> ((1 <= (Znth k_id699 right 0)) & ((Znth k_id699 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id701::int. (((0 <= k_id701) & (k_id701 < i)) \<longrightarrow> ((Znth (Znth k_id701 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id702::int. ((((0 <= v_id702) & (v_id702 < 1001)) & ((Znth v_id702 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id703::int. (((0 <= k_id703) & (k_id703 < i)) & ((Znth k_id703 left 0) = v_id702))))) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)))
  ** (IntArray.full a n left)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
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
      (\<forall> k_id705::int. (((0 <= k_id705) & (k_id705 < m)) \<longrightarrow> ((1 <= (Znth k_id705 right 0)) & ((Znth k_id705 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id707::int. (((0 <= k_id707) & (k_id707 < i)) \<longrightarrow> ((Znth (Znth k_id707 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id708::int. ((((0 <= v_id708) & (v_id708 < 1001)) & ((Znth v_id708 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id709::int. (((0 <= k_id709) & (k_id709 < i)) & ((Znth k_id709 left 0) = v_id708))))) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)))
  ** (IntArray.full a n left)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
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
      (\<forall> k_id711::int. (((0 <= k_id711) & (k_id711 < m)) \<longrightarrow> ((1 <= (Znth k_id711 right 0)) & ((Znth k_id711 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id713::int. (((0 <= k_id713) & (k_id713 < i)) \<longrightarrow> ((Znth (Znth k_id713 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id714::int. ((((0 <= v_id714) & (v_id714 < 1001)) & ((Znth v_id714 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id715::int. (((0 <= k_id715) & (k_id715 < i)) & ((Znth k_id715 left 0) = v_id714))))) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> k_id717::int. (((0 <= k_id717) & (k_id717 < m)) \<longrightarrow> ((1 <= (Znth k_id717 right 0)) & ((Znth k_id717 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id719::int. (((0 <= k_id719) & (k_id719 < i)) \<longrightarrow> ((Znth (Znth k_id719 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id720::int. ((((0 <= v_id720) & (v_id720 < 1001)) & ((Znth v_id720 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id721::int. (((0 <= k_id721) & (k_id721 < i)) & ((Znth k_id721 left 0) = v_id720))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> k_id723::int. (((0 <= k_id723) & (k_id723 < m)) \<longrightarrow> ((1 <= (Znth k_id723 right 0)) & ((Znth k_id723 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id725::int. (((0 <= k_id725) & (k_id725 < n)) \<longrightarrow> ((Znth (Znth k_id725 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id726::int. ((((0 <= v_id726) & (v_id726 < 1001)) & ((Znth v_id726 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id727::int. (((0 <= k_id727) & (k_id727 < n)) & ((Znth k_id727 left 0) = v_id726))))) \<longrightarrow>
      (\<forall> k_id728::int. (((0 <= k_id728) & (k_id728 < j)) \<longrightarrow> ((Znth (Znth k_id728 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> k_id730::int. (((0 <= k_id730) & (k_id730 < m)) \<longrightarrow> ((1 <= (Znth k_id730 right 0)) & ((Znth k_id730 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id732::int. (((0 <= k_id732) & (k_id732 < n)) \<longrightarrow> ((Znth (Znth k_id732 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id733::int. ((((0 <= v_id733) & (v_id733 < 1001)) & ((Znth v_id733 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id734::int. (((0 <= k_id734) & (k_id734 < n)) & ((Znth k_id734 left 0) = v_id733))))) \<longrightarrow>
      (\<forall> k_id735::int. (((0 <= k_id735) & (k_id735 < j)) \<longrightarrow> ((Znth (Znth k_id735 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((Znth (Znth j right 0) seen_l 0) = 0) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)
  ** (IntArray.full b m right)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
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
      (\<forall> k_id737::int. (((0 <= k_id737) & (k_id737 < m)) \<longrightarrow> ((1 <= (Znth k_id737 right 0)) & ((Znth k_id737 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id739::int. (((0 <= k_id739) & (k_id739 < n)) \<longrightarrow> ((Znth (Znth k_id739 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id740::int. ((((0 <= v_id740) & (v_id740 < 1001)) & ((Znth v_id740 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id741::int. (((0 <= k_id741) & (k_id741 < n)) & ((Znth k_id741 left 0) = v_id740))))) \<longrightarrow>
      (\<forall> k_id742::int. (((0 <= k_id742) & (k_id742 < j)) \<longrightarrow> ((Znth (Znth k_id742 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((Znth (Znth j right 0) seen_l 0) = 0) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)
  ** (IntArray.full b m right)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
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
      (\<forall> i_id744::int. (((0 <= i_id744) & (i_id744 < m)) \<longrightarrow> ((1 <= (Znth i_id744 right 0)) & ((Znth i_id744 right 0) <= 1000)))) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      ((  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''seen'') (1001::int))
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id746::int. (((0 <= k_id746) & (k_id746 < m)) \<longrightarrow> ((1 <= (Znth k_id746 right 0)) & ((Znth k_id746 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001))\<rceil>\<^sub>p &&
  \<lceil>(((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) < INT_MAX)\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.undef_full ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001))))))) \<or>
(
(\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (\<forall> i_id747::int. (((0 <= i_id747) & (i_id747 < n)) \<longrightarrow> ((1 <= (Znth i_id747 left 0)) & ((Znth i_id747 left 0) <= 1000)))) \<longrightarrow>
      (\<forall> i_id748::int. (((0 <= i_id748) & (i_id748 < m)) \<longrightarrow> ((1 <= (Znth i_id748 right 0)) & ((Znth i_id748 right 0) <= 1000)))) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      ((  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''seen'') (1001::int))) |-- (  (CharArray.undef_full ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001)))))))"

abbreviation solver_entail_wit_1_split_goal_spatial :: "bool" where
  "solver_entail_wit_1_split_goal_spatial \<equiv>
    (\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i left 0)) & ((Znth i left 0) <= 1000)))) \<longrightarrow>
      (\<forall> i_id750::int. (((0 <= i_id750) & (i_id750 < m)) \<longrightarrow> ((1 <= (Znth i_id750 right 0)) & ((Znth i_id750 right 0) <= 1000)))) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      ((  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''seen'') (1001::int))) |-- (  (CharArray.undef_full ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001))))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (left::(int list)) (right::(int list)) (a::int) (n::int) (b::int) (m::int) (retval::int).
      ((retval = ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k left 0)) & ((Znth k left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id752::int. (((0 <= k_id752) & (k_id752 < m)) \<longrightarrow> ((1 <= (Znth k_id752 right 0)) & ((Znth k_id752 right 0) <= 1000)))) \<longrightarrow>
      (0 <= ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001)) \<longrightarrow>
      (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) < INT_MAX) \<longrightarrow>
      ((  (CharArray.full ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) (repeat_Z (0::int) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) :: (int list)))
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)) |-- (  EX seen_l::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id753::int. (((0 <= k_id753) & (k_id753 < n)) \<longrightarrow> ((1 <= (Znth k_id753 left 0)) & ((Znth k_id753 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id754::int. (((0 <= k_id754) & (k_id754 < m)) \<longrightarrow> ((1 <= (Znth k_id754 right 0)) & ((Znth k_id754 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id756::int. (((0 <= k_id756) & (k_id756 < 0)) \<longrightarrow> ((Znth (Znth k_id756 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id757::int. ((((0 <= v_id757) & (v_id757 < 1001)) & ((Znth v_id757 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id758::int. (((0 <= k_id758) & (k_id758 < 0)) & ((Znth k_id758 left 0) = v_id757)))))\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)))))) \<or>
(
(\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (retval::int).
      ((retval = ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char))))) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k_id759::int. (((0 <= k_id759) & (k_id759 < n)) \<longrightarrow> ((1 <= (Znth k_id759 left 0)) & ((Znth k_id759 left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id760::int. (((0 <= k_id760) & (k_id760 < m)) \<longrightarrow> ((1 <= (Znth k_id760 right 0)) & ((Znth k_id760 right 0) <= 1000)))) \<longrightarrow>
      (0 <= ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001)) \<longrightarrow>
      (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) < INT_MAX) \<longrightarrow>
      ((  (CharArray.full ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) (repeat_Z (0::int) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) :: (int list)))) |-- (  EX seen_l::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id761::int. (((0 <= k_id761) & (k_id761 < n)) \<longrightarrow> ((1 <= (Znth k_id761 left 0)) & ((Znth k_id761 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id762::int. (((0 <= k_id762) & (k_id762 < m)) \<longrightarrow> ((1 <= (Znth k_id762 right 0)) & ((Znth k_id762 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id763::int. (((0 <= v_id763) & (v_id763 < 1001)) \<longrightarrow> (((Znth v_id763 seen_l 0) = 0) | ((Znth v_id763 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id764::int. (((0 <= k_id764) & (k_id764 < 0)) \<longrightarrow> ((Znth (Znth k_id764 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id765::int. ((((0 <= v_id765) & (v_id765 < 1001)) & ((Znth v_id765 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id766::int. (((0 <= k_id766) & (k_id766 < 0)) & ((Znth k_id766 left 0) = v_id765)))))\<rceil>\<^sub>p
  &&  (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l))))))"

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
      (\<forall> k_id768::int. (((0 <= k_id768) & (k_id768 < m)) \<longrightarrow> ((1 <= (Znth k_id768 right 0)) & ((Znth k_id768 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id770::int. (((0 <= k_id770) & (k_id770 < i)) \<longrightarrow> ((Znth (Znth k_id770 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id771::int. ((((0 <= v_id771) & (v_id771 < 1001)) & ((Znth v_id771 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id772::int. (((0 <= k_id772) & (k_id772 < i)) & ((Znth k_id772 left 0) = v_id771))))) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)))
  ** (IntArray.full a n left)
  ** (IntArray.full b m right)) |-- (  EX seen_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id773::int. (((0 <= k_id773) & (k_id773 < n)) \<longrightarrow> ((1 <= (Znth k_id773 left 0)) & ((Znth k_id773 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id774::int. (((0 <= k_id774) & (k_id774 < m)) \<longrightarrow> ((1 <= (Znth k_id774 right 0)) & ((Znth k_id774 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l_2) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id775::int. (((0 <= v_id775) & (v_id775 < 1001)) \<longrightarrow> (((Znth v_id775 seen_l_2 0) = 0) | ((Znth v_id775 seen_l_2 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id776::int. (((0 <= k_id776) & (k_id776 < (i + 1))) \<longrightarrow> ((Znth (Znth k_id776 left 0) seen_l_2 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id777::int. ((((0 <= v_id777) & (v_id777 < 1001)) & ((Znth v_id777 seen_l_2 0) = 1)) \<longrightarrow> (\<exists> k_id778::int. (((0 <= k_id778) & (k_id778 < (i + 1))) & ((Znth k_id778 left 0) = v_id777)))))\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l_2)))))) \<or>
(
(\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (seen_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k_id779::int. (((0 <= k_id779) & (k_id779 < n)) \<longrightarrow> ((1 <= (Znth k_id779 left 0)) & ((Znth k_id779 left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id780::int. (((0 <= k_id780) & (k_id780 < m)) \<longrightarrow> ((1 <= (Znth k_id780 right 0)) & ((Znth k_id780 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v_id781::int. (((0 <= v_id781) & (v_id781 < 1001)) \<longrightarrow> (((Znth v_id781 seen_l 0) = 0) | ((Znth v_id781 seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id782::int. (((0 <= k_id782) & (k_id782 < i)) \<longrightarrow> ((Znth (Znth k_id782 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id783::int. ((((0 <= v_id783) & (v_id783 < 1001)) & ((Znth v_id783 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id784::int. (((0 <= k_id784) & (k_id784 < i)) & ((Znth k_id784 left 0) = v_id783))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> v_id785::int. ((((0 <= v_id785) & (v_id785 < 1001)) & ((Znth v_id785 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1)) \<longrightarrow> (\<exists> k_id786::int. (((0 <= k_id786) & (k_id786 < (i + 1))) & ((Znth k_id786 left 0) = v_id785)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id787::int. (((0 <= k_id787) & (k_id787 < (i + 1))) \<longrightarrow> ((Znth (Znth k_id787 left 0) (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id788::int. (((0 <= v_id788) & (v_id788 < 1001)) \<longrightarrow> (((Znth v_id788 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 0) | ((Znth v_id788 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1))))\<rceil>\<^sub>p &&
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
      (\<forall> k_id790::int. (((0 <= k_id790) & (k_id790 < m)) \<longrightarrow> ((1 <= (Znth k_id790 right 0)) & ((Znth k_id790 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id792::int. (((0 <= k_id792) & (k_id792 < i)) \<longrightarrow> ((Znth (Znth k_id792 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id793::int. ((((0 <= v_id793) & (v_id793 < 1001)) & ((Znth v_id793 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id794::int. (((0 <= k_id794) & (k_id794 < i)) & ((Znth k_id794 left 0) = v_id793))))) \<longrightarrow>
      (\<forall> v_id795::int. ((((0 <= v_id795) & (v_id795 < 1001)) & ((Znth v_id795 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1)) \<longrightarrow> (\<exists> k_id796::int. (((0 <= k_id796) & (k_id796 < (i + 1))) & ((Znth k_id796 left 0) = v_id795)))))))"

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
      (\<forall> k_id798::int. (((0 <= k_id798) & (k_id798 < m)) \<longrightarrow> ((1 <= (Znth k_id798 right 0)) & ((Znth k_id798 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id800::int. (((0 <= k_id800) & (k_id800 < i)) \<longrightarrow> ((Znth (Znth k_id800 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id801::int. ((((0 <= v_id801) & (v_id801 < 1001)) & ((Znth v_id801 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id802::int. (((0 <= k_id802) & (k_id802 < i)) & ((Znth k_id802 left 0) = v_id801))))) \<longrightarrow>
      (\<forall> k_id803::int. (((0 <= k_id803) & (k_id803 < (i + 1))) \<longrightarrow> ((Znth (Znth k_id803 left 0) (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1)))))"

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
      (\<forall> k_id805::int. (((0 <= k_id805) & (k_id805 < m)) \<longrightarrow> ((1 <= (Znth k_id805 right 0)) & ((Znth k_id805 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id807::int. (((0 <= k_id807) & (k_id807 < i)) \<longrightarrow> ((Znth (Znth k_id807 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id808::int. ((((0 <= v_id808) & (v_id808 < 1001)) & ((Znth v_id808 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id809::int. (((0 <= k_id809) & (k_id809 < i)) & ((Znth k_id809 left 0) = v_id808))))) \<longrightarrow>
      (\<forall> v_id810::int. (((0 <= v_id810) & (v_id810 < 1001)) \<longrightarrow> (((Znth v_id810 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 0) | ((Znth v_id810 (replace_Znth (Znth i left 0) (1::int) seen_l :: (int list)) 0) = 1))))))"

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
      (\<forall> k_id812::int. (((0 <= k_id812) & (k_id812 < m)) \<longrightarrow> ((1 <= (Znth k_id812 right 0)) & ((Znth k_id812 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id814::int. (((0 <= k_id814) & (k_id814 < i)) \<longrightarrow> ((Znth (Znth k_id814 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id815::int. ((((0 <= v_id815) & (v_id815 < 1001)) & ((Znth v_id815 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id816::int. (((0 <= k_id816) & (k_id816 < i)) & ((Znth k_id816 left 0) = v_id815))))) \<longrightarrow>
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
      (\<forall> k_id818::int. (((0 <= k_id818) & (k_id818 < m)) \<longrightarrow> ((1 <= (Znth k_id818 right 0)) & ((Znth k_id818 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id820::int. (((0 <= k_id820) & (k_id820 < i)) \<longrightarrow> ((Znth (Znth k_id820 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id821::int. ((((0 <= v_id821) & (v_id821 < 1001)) & ((Znth v_id821 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id822::int. (((0 <= k_id822) & (k_id822 < i)) & ((Znth k_id822 left 0) = v_id821))))) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)) |-- (  EX seen_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id823::int. (((0 <= k_id823) & (k_id823 < n)) \<longrightarrow> ((1 <= (Znth k_id823 left 0)) & ((Znth k_id823 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id824::int. (((0 <= k_id824) & (k_id824 < m)) \<longrightarrow> ((1 <= (Znth k_id824 right 0)) & ((Znth k_id824 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= m)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l_2) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id825::int. (((0 <= v_id825) & (v_id825 < 1001)) \<longrightarrow> (((Znth v_id825 seen_l_2 0) = 0) | ((Znth v_id825 seen_l_2 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id826::int. (((0 <= k_id826) & (k_id826 < n)) \<longrightarrow> ((Znth (Znth k_id826 left 0) seen_l_2 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id827::int. ((((0 <= v_id827) & (v_id827 < 1001)) & ((Znth v_id827 seen_l_2 0) = 1)) \<longrightarrow> (\<exists> k_id828::int. (((0 <= k_id828) & (k_id828 < n)) & ((Znth k_id828 left 0) = v_id827)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id829::int. (((0 <= k_id829) & (k_id829 < 0)) \<longrightarrow> ((Znth (Znth k_id829 right 0) seen_l_2 0) = 0)))\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l_2)))))) \<or>
(
(\<forall> (left::(int list)) (right::(int list)) (n::int) (m::int) (seen_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000) \<longrightarrow>
      (n = (Zlength left)) \<longrightarrow>
      (m = (Zlength right)) \<longrightarrow>
      (\<forall> k_id830::int. (((0 <= k_id830) & (k_id830 < n)) \<longrightarrow> ((1 <= (Znth k_id830 left 0)) & ((Znth k_id830 left 0) <= 1000)))) \<longrightarrow>
      (\<forall> k_id831::int. (((0 <= k_id831) & (k_id831 < m)) \<longrightarrow> ((1 <= (Znth k_id831 right 0)) & ((Znth k_id831 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v_id832::int. (((0 <= v_id832) & (v_id832 < 1001)) \<longrightarrow> (((Znth v_id832 seen_l 0) = 0) | ((Znth v_id832 seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id833::int. (((0 <= k_id833) & (k_id833 < i)) \<longrightarrow> ((Znth (Znth k_id833 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id834::int. ((((0 <= v_id834) & (v_id834 < 1001)) & ((Znth v_id834 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id835::int. (((0 <= k_id835) & (k_id835 < i)) & ((Znth k_id835 left 0) = v_id834))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id836::int. (((0 <= k_id836) & (k_id836 < 0)) \<longrightarrow> ((Znth (Znth k_id836 right 0) seen_l 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id837::int. ((((0 <= v_id837) & (v_id837 < 1001)) & ((Znth v_id837 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id838::int. (((0 <= k_id838) & (k_id838 < n)) & ((Znth k_id838 left 0) = v_id837)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id839::int. (((0 <= k_id839) & (k_id839 < n)) \<longrightarrow> ((Znth (Znth k_id839 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p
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
      (\<forall> k_id841::int. (((0 <= k_id841) & (k_id841 < m)) \<longrightarrow> ((1 <= (Znth k_id841 right 0)) & ((Znth k_id841 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id843::int. (((0 <= k_id843) & (k_id843 < i)) \<longrightarrow> ((Znth (Znth k_id843 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id844::int. ((((0 <= v_id844) & (v_id844 < 1001)) & ((Znth v_id844 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id845::int. (((0 <= k_id845) & (k_id845 < i)) & ((Znth k_id845 left 0) = v_id844))))) \<longrightarrow>
      (\<forall> k_id846::int. (((0 <= k_id846) & (k_id846 < 0)) \<longrightarrow> ((Znth (Znth k_id846 right 0) seen_l 0) = 0)))))"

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
      (\<forall> k_id848::int. (((0 <= k_id848) & (k_id848 < m)) \<longrightarrow> ((1 <= (Znth k_id848 right 0)) & ((Znth k_id848 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id850::int. (((0 <= k_id850) & (k_id850 < i)) \<longrightarrow> ((Znth (Znth k_id850 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id851::int. ((((0 <= v_id851) & (v_id851 < 1001)) & ((Znth v_id851 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id852::int. (((0 <= k_id852) & (k_id852 < i)) & ((Znth k_id852 left 0) = v_id851))))) \<longrightarrow>
      (\<forall> v_id853::int. ((((0 <= v_id853) & (v_id853 < 1001)) & ((Znth v_id853 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id854::int. (((0 <= k_id854) & (k_id854 < n)) & ((Znth k_id854 left 0) = v_id853)))))))"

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
      (\<forall> k_id856::int. (((0 <= k_id856) & (k_id856 < m)) \<longrightarrow> ((1 <= (Znth k_id856 right 0)) & ((Znth k_id856 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id858::int. (((0 <= k_id858) & (k_id858 < i)) \<longrightarrow> ((Znth (Znth k_id858 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id859::int. ((((0 <= v_id859) & (v_id859 < 1001)) & ((Znth v_id859 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id860::int. (((0 <= k_id860) & (k_id860 < i)) & ((Znth k_id860 left 0) = v_id859))))) \<longrightarrow>
      (\<forall> k_id861::int. (((0 <= k_id861) & (k_id861 < n)) \<longrightarrow> ((Znth (Znth k_id861 left 0) seen_l 0) = 1)))))"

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
      (\<forall> k_id863::int. (((0 <= k_id863) & (k_id863 < m)) \<longrightarrow> ((1 <= (Znth k_id863 right 0)) & ((Znth k_id863 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id865::int. (((0 <= k_id865) & (k_id865 < n)) \<longrightarrow> ((Znth (Znth k_id865 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id866::int. ((((0 <= v_id866) & (v_id866 < 1001)) & ((Znth v_id866 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id867::int. (((0 <= k_id867) & (k_id867 < n)) & ((Znth k_id867 left 0) = v_id866))))) \<longrightarrow>
      (\<forall> k_id868::int. (((0 <= k_id868) & (k_id868 < j)) \<longrightarrow> ((Znth (Znth k_id868 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((Znth (Znth j right 0) seen_l 0) = 0) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)
  ** (IntArray.full b m right)
  ** (IntArray.full a n left)) |-- (  EX seen_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id869::int. (((0 <= k_id869) & (k_id869 < n)) \<longrightarrow> ((1 <= (Znth k_id869 left 0)) & ((Znth k_id869 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id870::int. (((0 <= k_id870) & (k_id870 < m)) \<longrightarrow> ((1 <= (Znth k_id870 right 0)) & ((Znth k_id870 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= m)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l_2) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id871::int. (((0 <= v_id871) & (v_id871 < 1001)) \<longrightarrow> (((Znth v_id871 seen_l_2 0) = 0) | ((Znth v_id871 seen_l_2 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id872::int. (((0 <= k_id872) & (k_id872 < n)) \<longrightarrow> ((Znth (Znth k_id872 left 0) seen_l_2 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id873::int. ((((0 <= v_id873) & (v_id873 < 1001)) & ((Znth v_id873 seen_l_2 0) = 1)) \<longrightarrow> (\<exists> k_id874::int. (((0 <= k_id874) & (k_id874 < n)) & ((Znth k_id874 left 0) = v_id873)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id875::int. (((0 <= k_id875) & (k_id875 < (j + 1))) \<longrightarrow> ((Znth (Znth k_id875 right 0) seen_l_2 0) = 0)))\<rceil>\<^sub>p
  &&  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l_2)))))"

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
      (\<forall> k_id877::int. (((0 <= k_id877) & (k_id877 < m)) \<longrightarrow> ((1 <= (Znth k_id877 right 0)) & ((Znth k_id877 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id879::int. (((0 <= k_id879) & (k_id879 < n)) \<longrightarrow> ((Znth (Znth k_id879 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id880::int. ((((0 <= v_id880) & (v_id880 < 1001)) & ((Znth v_id880 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id881::int. (((0 <= k_id881) & (k_id881 < n)) & ((Znth k_id881 left 0) = v_id880))))) \<longrightarrow>
      (\<forall> k_id882::int. (((0 <= k_id882) & (k_id882 < j)) \<longrightarrow> ((Znth (Znth k_id882 right 0) seen_l 0) = 0))) \<longrightarrow>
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
      (\<forall> k_id884::int. (((0 <= k_id884) & (k_id884 < m)) \<longrightarrow> ((1 <= (Znth k_id884 right 0)) & ((Znth k_id884 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id886::int. (((0 <= k_id886) & (k_id886 < n)) \<longrightarrow> ((Znth (Znth k_id886 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id887::int. ((((0 <= v_id887) & (v_id887 < 1001)) & ((Znth v_id887 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id888::int. (((0 <= k_id888) & (k_id888 < n)) & ((Znth k_id888 left 0) = v_id887))))) \<longrightarrow>
      (\<forall> k_id889::int. (((0 <= k_id889) & (k_id889 < j)) \<longrightarrow> ((Znth (Znth k_id889 right 0) seen_l 0) = 0))) \<longrightarrow>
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
      (\<forall> k_id891::int. (((0 <= k_id891) & (k_id891 < m)) \<longrightarrow> ((1 <= (Znth k_id891 right 0)) & ((Znth k_id891 right 0) <= 1000)))) \<longrightarrow>
      (0 <= ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001)) \<longrightarrow>
      (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) < INT_MAX) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.undef_full ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001))) |-- (  \<lceil>(0 <= ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001))\<rceil>\<^sub>p &&
  \<lceil>(((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 127)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id892::int. (((0 <= k_id892) & (k_id892 < n)) \<longrightarrow> ((1 <= (Znth k_id892 left 0)) & ((Znth k_id892 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id893::int. (((0 <= k_id893) & (k_id893 < m)) \<longrightarrow> ((1 <= (Znth k_id893 right 0)) & ((Znth k_id893 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001))\<rceil>\<^sub>p &&
  \<lceil>(((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001) < INT_MAX)\<rceil>\<^sub>p
  &&  (CharArray.undef_full ((cenv_variable_address qcp_selected_env ''seen'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)) * 1001))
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
      (\<forall> k_id895::int. (((0 <= k_id895) & (k_id895 < m)) \<longrightarrow> ((1 <= (Znth k_id895 right 0)) & ((Znth k_id895 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id897::int. (((0 <= k_id897) & (k_id897 < i)) \<longrightarrow> ((Znth (Znth k_id897 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id898::int. ((((0 <= v_id898) & (v_id898 < 1001)) & ((Znth v_id898 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id899::int. (((0 <= k_id899) & (k_id899 < i)) & ((Znth k_id899 left 0) = v_id898))))) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id900::int. (((0 <= k_id900) & (k_id900 < n)) \<longrightarrow> ((1 <= (Znth k_id900 left 0)) & ((Znth k_id900 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id901::int. (((0 <= k_id901) & (k_id901 < m)) \<longrightarrow> ((1 <= (Znth k_id901 right 0)) & ((Znth k_id901 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id902::int. (((0 <= v_id902) & (v_id902 < 1001)) \<longrightarrow> (((Znth v_id902 seen_l 0) = 0) | ((Znth v_id902 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id903::int. (((0 <= k_id903) & (k_id903 < i)) \<longrightarrow> ((Znth (Znth k_id903 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id904::int. ((((0 <= v_id904) & (v_id904 < 1001)) & ((Znth v_id904 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id905::int. (((0 <= k_id905) & (k_id905 < i)) & ((Znth k_id905 left 0) = v_id904)))))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i left 0))
  ** (IntArray.missing_i a i (0::int) n left)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)))))"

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
      (\<forall> k_id907::int. (((0 <= k_id907) & (k_id907 < m)) \<longrightarrow> ((1 <= (Znth k_id907 right 0)) & ((Znth k_id907 right 0) <= 1000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id909::int. (((0 <= k_id909) & (k_id909 < i)) \<longrightarrow> ((Znth (Znth k_id909 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id910::int. ((((0 <= v_id910) & (v_id910 < 1001)) & ((Znth v_id910 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id911::int. (((0 <= k_id911) & (k_id911 < i)) & ((Znth k_id911 left 0) = v_id910))))) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id912::int. (((0 <= k_id912) & (k_id912 < n)) \<longrightarrow> ((1 <= (Znth k_id912 left 0)) & ((Znth k_id912 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id913::int. (((0 <= k_id913) & (k_id913 < m)) \<longrightarrow> ((1 <= (Znth k_id913 right 0)) & ((Znth k_id913 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id914::int. (((0 <= v_id914) & (v_id914 < 1001)) \<longrightarrow> (((Znth v_id914 seen_l 0) = 0) | ((Znth v_id914 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id915::int. (((0 <= k_id915) & (k_id915 < i)) \<longrightarrow> ((Znth (Znth k_id915 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id916::int. ((((0 <= v_id916) & (v_id916 < 1001)) & ((Znth v_id916 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id917::int. (((0 <= k_id917) & (k_id917 < i)) & ((Znth k_id917 left 0) = v_id916)))))\<rceil>\<^sub>p
  &&  (undef_store_char ((cenv_variable_address qcp_selected_env ''seen'') + ((Znth i left 0) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.missing_i (cenv_variable_address qcp_selected_env ''seen'') (Znth i left 0) (0::int) (1001::int) seen_l)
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
      (\<forall> k_id919::int. (((0 <= k_id919) & (k_id919 < m)) \<longrightarrow> ((1 <= (Znth k_id919 right 0)) & ((Znth k_id919 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id921::int. (((0 <= k_id921) & (k_id921 < n)) \<longrightarrow> ((Znth (Znth k_id921 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id922::int. ((((0 <= v_id922) & (v_id922 < 1001)) & ((Znth v_id922 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id923::int. (((0 <= k_id923) & (k_id923 < n)) & ((Znth k_id923 left 0) = v_id922))))) \<longrightarrow>
      (\<forall> k_id924::int. (((0 <= k_id924) & (k_id924 < j)) \<longrightarrow> ((Znth (Znth k_id924 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((  (IntArray.full a n left)
  ** (IntArray.full b m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)) |-- (  \<lceil>(j < m)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id925::int. (((0 <= k_id925) & (k_id925 < n)) \<longrightarrow> ((1 <= (Znth k_id925 left 0)) & ((Znth k_id925 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id926::int. (((0 <= k_id926) & (k_id926 < m)) \<longrightarrow> ((1 <= (Znth k_id926 right 0)) & ((Znth k_id926 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= m)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id927::int. (((0 <= v_id927) & (v_id927 < 1001)) \<longrightarrow> (((Znth v_id927 seen_l 0) = 0) | ((Znth v_id927 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id928::int. (((0 <= k_id928) & (k_id928 < n)) \<longrightarrow> ((Znth (Znth k_id928 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id929::int. ((((0 <= v_id929) & (v_id929 < 1001)) & ((Znth v_id929 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id930::int. (((0 <= k_id930) & (k_id930 < n)) & ((Znth k_id930 left 0) = v_id929)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id931::int. (((0 <= k_id931) & (k_id931 < j)) \<longrightarrow> ((Znth (Znth k_id931 right 0) seen_l 0) = 0)))\<rceil>\<^sub>p
  &&  ((b + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j right 0))
  ** (IntArray.missing_i b j (0::int) m right)
  ** (IntArray.full a n left)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)))))"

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
      (\<forall> k_id933::int. (((0 <= k_id933) & (k_id933 < m)) \<longrightarrow> ((1 <= (Znth k_id933 right 0)) & ((Znth k_id933 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id935::int. (((0 <= k_id935) & (k_id935 < n)) \<longrightarrow> ((Znth (Znth k_id935 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id936::int. ((((0 <= v_id936) & (v_id936 < 1001)) & ((Znth v_id936 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id937::int. (((0 <= k_id937) & (k_id937 < n)) & ((Znth k_id937 left 0) = v_id936))))) \<longrightarrow>
      (\<forall> k_id938::int. (((0 <= k_id938) & (k_id938 < j)) \<longrightarrow> ((Znth (Znth k_id938 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((  (IntArray.full b m right)
  ** (IntArray.full a n left)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)) |-- (  \<lceil>(j < m)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id939::int. (((0 <= k_id939) & (k_id939 < n)) \<longrightarrow> ((1 <= (Znth k_id939 left 0)) & ((Znth k_id939 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id940::int. (((0 <= k_id940) & (k_id940 < m)) \<longrightarrow> ((1 <= (Znth k_id940 right 0)) & ((Znth k_id940 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= m)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id941::int. (((0 <= v_id941) & (v_id941 < 1001)) \<longrightarrow> (((Znth v_id941 seen_l 0) = 0) | ((Znth v_id941 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id942::int. (((0 <= k_id942) & (k_id942 < n)) \<longrightarrow> ((Znth (Znth k_id942 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id943::int. ((((0 <= v_id943) & (v_id943 < 1001)) & ((Znth v_id943 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id944::int. (((0 <= k_id944) & (k_id944 < n)) & ((Znth k_id944 left 0) = v_id943)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id945::int. (((0 <= k_id945) & (k_id945 < j)) \<longrightarrow> ((Znth (Znth k_id945 right 0) seen_l 0) = 0)))\<rceil>\<^sub>p
  &&  (store_char ((cenv_variable_address qcp_selected_env ''seen'') + ((Znth j right 0) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth (Znth j right 0) seen_l 0))
  ** (CharArray.missing_i (cenv_variable_address qcp_selected_env ''seen'') (Znth j right 0) (0::int) (1001::int) seen_l)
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
      (\<forall> k_id947::int. (((0 <= k_id947) & (k_id947 < m)) \<longrightarrow> ((1 <= (Znth k_id947 right 0)) & ((Znth k_id947 right 0) <= 1000)))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((Zlength seen_l) = 1001) \<longrightarrow>
      (\<forall> v::int. (((0 <= v) & (v < 1001)) \<longrightarrow> (((Znth v seen_l 0) = 0) | ((Znth v seen_l 0) = 1)))) \<longrightarrow>
      (\<forall> k_id949::int. (((0 <= k_id949) & (k_id949 < n)) \<longrightarrow> ((Znth (Znth k_id949 left 0) seen_l 0) = 1))) \<longrightarrow>
      (\<forall> v_id950::int. ((((0 <= v_id950) & (v_id950 < 1001)) & ((Znth v_id950 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id951::int. (((0 <= k_id951) & (k_id951 < n)) & ((Znth k_id951 left 0) = v_id950))))) \<longrightarrow>
      (\<forall> k_id952::int. (((0 <= k_id952) & (k_id952 < j)) \<longrightarrow> ((Znth (Znth k_id952 right 0) seen_l 0) = 0))) \<longrightarrow>
      ((Znth (Znth j right 0) seen_l 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)
  ** (IntArray.full b m right)
  ** (IntArray.full a n left)) |-- (  \<lceil>(j < m)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength left))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength right))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id953::int. (((0 <= k_id953) & (k_id953 < n)) \<longrightarrow> ((1 <= (Znth k_id953 left 0)) & ((Znth k_id953 left 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id954::int. (((0 <= k_id954) & (k_id954 < m)) \<longrightarrow> ((1 <= (Znth k_id954 right 0)) & ((Znth k_id954 right 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= m)\<rceil>\<^sub>p &&
  \<lceil>((Zlength seen_l) = 1001)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id955::int. (((0 <= v_id955) & (v_id955 < 1001)) \<longrightarrow> (((Znth v_id955 seen_l 0) = 0) | ((Znth v_id955 seen_l 0) = 1))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id956::int. (((0 <= k_id956) & (k_id956 < n)) \<longrightarrow> ((Znth (Znth k_id956 left 0) seen_l 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> v_id957::int. ((((0 <= v_id957) & (v_id957 < 1001)) & ((Znth v_id957 seen_l 0) = 1)) \<longrightarrow> (\<exists> k_id958::int. (((0 <= k_id958) & (k_id958 < n)) & ((Znth k_id958 left 0) = v_id957)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id959::int. (((0 <= k_id959) & (k_id959 < j)) \<longrightarrow> ((Znth (Znth k_id959 right 0) seen_l 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>((Znth (Znth j right 0) seen_l 0) ~= 0)\<rceil>\<^sub>p
  &&  ((b + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j right 0))
  ** (IntArray.missing_i b j (0::int) m right)
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''seen'') (1001::int) seen_l)
  ** (IntArray.full a n left)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "IntArray.missing_i", "Some", "None", "Spec", "replace_Znth", "repeat_Z", "CharArray.undef_full", "IntArray.full", "INT_MAX", "Zlength", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P002_1382A_common_subsequence_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct 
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
