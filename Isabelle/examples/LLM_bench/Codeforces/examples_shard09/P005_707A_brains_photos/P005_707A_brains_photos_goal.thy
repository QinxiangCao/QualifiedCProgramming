theory P005_707A_brains_photos_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P005_707A_brains_photos_lib"
begin

named_theorems P005_707A_brains_photos_goal_vc_proofs "Primary VC proofs"

locale P005_707A_brains_photos_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) default__List_Z.
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((Zlength (Znth i photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> i_id469::int. (((0 <= i_id469) & (i_id469 < n)) \<longrightarrow> (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> (((((((Znth j (Znth i_id469 photo default__List_Z) 0) = 67) | ((Znth j (Znth i_id469 photo default__List_Z) 0) = 77)) | ((Znth j (Znth i_id469 photo default__List_Z) 0) = 89)) | ((Znth j (Znth i_id469 photo default__List_Z) 0) = 87)) | ((Znth j (Znth i_id469 photo default__List_Z) 0) = 71)) | ((Znth j (Znth i_id469 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''px'') # PTR |-> px)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      ((n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id472::int. (((0 <= r_id472) & (r_id472 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id472 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id472 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id472 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id472 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id472 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id472 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''px'') # PTR |-> px)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  \<lceil>((n * m) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n * m))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      ((i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id476::int. (((0 <= r_id476) & (r_id476 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id476 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id476 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id476 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id476 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id476 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id476 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''px'') # PTR |-> px)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(67 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 67)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id480::int. (((0 <= r_id480) & (r_id480 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id480 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id480 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id480 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id480 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id480 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id480 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''px'') # PTR |-> px)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(77 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 77)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) ~= 77) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id484::int. (((0 <= r_id484) & (r_id484 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id484 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id484 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id484 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id484 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id484 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id484 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''px'') # PTR |-> px)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(89 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 89)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) = 77) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id488::int. (((0 <= r_id488) & (r_id488 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id488 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id488 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id488 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id488 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id488 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id488 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''px'') # PTR |-> px)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) = 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id492::int. (((0 <= r_id492) & (r_id492 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id492 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id492 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id492 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id492 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id492 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id492 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''px'') # PTR |-> px)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) = 89) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 77) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id496::int. (((0 <= r_id496) & (r_id496 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id496 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id496 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id496 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id496 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id496 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id496 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''px'') # PTR |-> px)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      ((i >= (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id500::int. (((0 <= r_id500) & (r_id500 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id500 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id500 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id500 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id500 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id500 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id500 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''px'') # PTR |-> px)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) ~= 89) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 77) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id504::int. (((0 <= r_id504) & (r_id504 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id504 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id504 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id504 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id504 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id504 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id504 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''px'') # PTR |-> px)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) ~= 89) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 77) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id508::int. (((0 <= r_id508) & (r_id508 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id508 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id508 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id508 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id508 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id508 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id508 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''px'') # PTR |-> px)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) default__List_Z.
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((Zlength (Znth i photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> i_id512::int. (((0 <= i_id512) & (i_id512 < n)) \<longrightarrow> (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> (((((((Znth j (Znth i_id512 photo default__List_Z) 0) = 67) | ((Znth j (Znth i_id512 photo default__List_Z) 0) = 77)) | ((Znth j (Znth i_id512 photo default__List_Z) 0) = 89)) | ((Znth j (Znth i_id512 photo default__List_Z) 0) = 87)) | ((Znth j (Znth i_id512 photo default__List_Z) 0) = 71)) | ((Znth j (Znth i_id512 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  \<lceil>(n = (Zlength photo))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id515::int. (((0 <= r_id515) & (r_id515 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id515 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id515 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id515 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id515 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id515 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id515 photo default__List_Z) 0) = 66))))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (concat photo :: (int list))) = (n * m))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (n * m))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89))))\<rceil>\<^sub>p
  &&  (CharArray.full px (n * m) (concat photo :: (int list)))))))) \<or>
(
(\<forall> (photo::((int list) list)) (n::int) (m::int) default__List_Z.
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (\<forall> i_id518::int. (((0 <= i_id518) & (i_id518 < n)) \<longrightarrow> ((Zlength (Znth i_id518 photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> i_id519::int. (((0 <= i_id519) & (i_id519 < n)) \<longrightarrow> (\<forall> j_id520::int. (((0 <= j_id520) & (j_id520 < m)) \<longrightarrow> (((((((Znth j_id520 (Znth i_id519 photo default__List_Z) 0) = 67) | ((Znth j_id520 (Znth i_id519 photo default__List_Z) 0) = 77)) | ((Znth j_id520 (Znth i_id519 photo default__List_Z) 0) = 89)) | ((Znth j_id520 (Znth i_id519 photo default__List_Z) 0) = 87)) | ((Znth j_id520 (Znth i_id519 photo default__List_Z) 0) = 71)) | ((Znth j_id520 (Znth i_id519 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id521::int. (((0 <= k_id521) & (k_id521 < 0)) \<longrightarrow> ((((Znth k_id521 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id521 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id521 (concat photo :: (int list)) 0) ~= 89))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (concat photo :: (int list))) = (n * m))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (photo::((int list) list)) (n::int) (m::int) default__List_Z.
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((Zlength (Znth i photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> i_id523::int. (((0 <= i_id523) & (i_id523 < n)) \<longrightarrow> (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> (((((((Znth j (Znth i_id523 photo default__List_Z) 0) = 67) | ((Znth j (Znth i_id523 photo default__List_Z) 0) = 77)) | ((Znth j (Znth i_id523 photo default__List_Z) 0) = 89)) | ((Znth j (Znth i_id523 photo default__List_Z) 0) = 87)) | ((Znth j (Znth i_id523 photo default__List_Z) 0) = 71)) | ((Znth j (Znth i_id523 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89))))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (photo::((int list) list)) (n::int) (m::int) default__List_Z.
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((Zlength (Znth i photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> i_id527::int. (((0 <= i_id527) & (i_id527 < n)) \<longrightarrow> (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> (((((((Znth j (Znth i_id527 photo default__List_Z) 0) = 67) | ((Znth j (Znth i_id527 photo default__List_Z) 0) = 77)) | ((Znth j (Znth i_id527 photo default__List_Z) 0) = 89)) | ((Znth j (Znth i_id527 photo default__List_Z) 0) = 87)) | ((Znth j (Znth i_id527 photo default__List_Z) 0) = 71)) | ((Znth j (Znth i_id527 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) ~= 89) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 77) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id530::int. (((0 <= r_id530) & (r_id530 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id530 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id530 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id530 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id530 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id530 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id530 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  \<lceil>(n = (Zlength photo))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id533::int. (((0 <= r_id533) & (r_id533 < n)) \<longrightarrow> ((Zlength (Znth r_id533 photo default__List_Z)) = m)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id534::int. (((0 <= r_id534) & (r_id534 < n)) \<longrightarrow> (\<forall> c_id535::int. (((0 <= c_id535) & (c_id535 < m)) \<longrightarrow> (((((((Znth c_id535 (Znth r_id534 photo default__List_Z) 0) = 67) | ((Znth c_id535 (Znth r_id534 photo default__List_Z) 0) = 77)) | ((Znth c_id535 (Znth r_id534 photo default__List_Z) 0) = 89)) | ((Znth c_id535 (Znth r_id534 photo default__List_Z) 0) = 87)) | ((Znth c_id535 (Znth r_id534 photo default__List_Z) 0) = 71)) | ((Znth c_id535 (Znth r_id534 photo default__List_Z) 0) = 66))))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (concat photo :: (int list))) = (n * m))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (n * m))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id536::int. (((0 <= k_id536) & (k_id536 < (i + 1))) \<longrightarrow> ((((Znth k_id536 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id536 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id536 (concat photo :: (int list)) 0) ~= 89))))\<rceil>\<^sub>p
  &&  (CharArray.full px (n * m) (concat photo :: (int list)))))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      ((i >= (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id538::int. (((0 <= r_id538) & (r_id538 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id538 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id538 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id538 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id538 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id538 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id538 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  EX out::bool.
  \<lceil>(Spec photo out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full px (n * m) (concat photo :: (int list)))))))) \<or>
(
(\<forall> (photo::((int list) list)) (n::int) (m::int) (i::int) default__List_Z.
      ((i >= (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r_id541::int. (((0 <= r_id541) & (r_id541 < n)) \<longrightarrow> ((Zlength (Znth r_id541 photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id542::int. (((0 <= r_id542) & (r_id542 < n)) \<longrightarrow> (\<forall> c_id543::int. (((0 <= c_id543) & (c_id543 < m)) \<longrightarrow> (((((((Znth c_id543 (Znth r_id542 photo default__List_Z) 0) = 67) | ((Znth c_id543 (Znth r_id542 photo default__List_Z) 0) = 77)) | ((Znth c_id543 (Znth r_id542 photo default__List_Z) 0) = 89)) | ((Znth c_id543 (Znth r_id542 photo default__List_Z) 0) = 87)) | ((Znth c_id543 (Znth r_id542 photo default__List_Z) 0) = 71)) | ((Znth c_id543 (Znth r_id542 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k_id544::int. (((0 <= k_id544) & (k_id544 < i)) \<longrightarrow> ((((Znth k_id544 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id544 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id544 (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out::bool.
  \<lceil>(Spec photo out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) = 77) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id546::int. (((0 <= r_id546) & (r_id546 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id546 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id546 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id546 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id546 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id546 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id546 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  EX out::bool.
  \<lceil>(Spec photo out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full px (n * m) (concat photo :: (int list)))))))) \<or>
(
(\<forall> (photo::((int list) list)) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) = 77) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r_id549::int. (((0 <= r_id549) & (r_id549 < n)) \<longrightarrow> ((Zlength (Znth r_id549 photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id550::int. (((0 <= r_id550) & (r_id550 < n)) \<longrightarrow> (\<forall> c_id551::int. (((0 <= c_id551) & (c_id551 < m)) \<longrightarrow> (((((((Znth c_id551 (Znth r_id550 photo default__List_Z) 0) = 67) | ((Znth c_id551 (Znth r_id550 photo default__List_Z) 0) = 77)) | ((Znth c_id551 (Znth r_id550 photo default__List_Z) 0) = 89)) | ((Znth c_id551 (Znth r_id550 photo default__List_Z) 0) = 87)) | ((Znth c_id551 (Znth r_id550 photo default__List_Z) 0) = 71)) | ((Znth c_id551 (Znth r_id550 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k_id552::int. (((0 <= k_id552) & (k_id552 < i)) \<longrightarrow> ((((Znth k_id552 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id552 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id552 (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out::bool.
  \<lceil>(Spec photo out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) = 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id554::int. (((0 <= r_id554) & (r_id554 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id554 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id554 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id554 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id554 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id554 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id554 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  EX out::bool.
  \<lceil>(Spec photo out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full px (n * m) (concat photo :: (int list)))))))) \<or>
(
(\<forall> (photo::((int list) list)) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) = 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r_id557::int. (((0 <= r_id557) & (r_id557 < n)) \<longrightarrow> ((Zlength (Znth r_id557 photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id558::int. (((0 <= r_id558) & (r_id558 < n)) \<longrightarrow> (\<forall> c_id559::int. (((0 <= c_id559) & (c_id559 < m)) \<longrightarrow> (((((((Znth c_id559 (Znth r_id558 photo default__List_Z) 0) = 67) | ((Znth c_id559 (Znth r_id558 photo default__List_Z) 0) = 77)) | ((Znth c_id559 (Znth r_id558 photo default__List_Z) 0) = 89)) | ((Znth c_id559 (Znth r_id558 photo default__List_Z) 0) = 87)) | ((Znth c_id559 (Znth r_id558 photo default__List_Z) 0) = 71)) | ((Znth c_id559 (Znth r_id558 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k_id560::int. (((0 <= k_id560) & (k_id560 < i)) \<longrightarrow> ((((Znth k_id560 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id560 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id560 (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out::bool.
  \<lceil>(Spec photo out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_4 :: "bool" where
  "solver_return_wit_4 \<equiv>
    (
(\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) = 89) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 77) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id562::int. (((0 <= r_id562) & (r_id562 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id562 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id562 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id562 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id562 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id562 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id562 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  EX out::bool.
  \<lceil>(Spec photo out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full px (n * m) (concat photo :: (int list)))))))) \<or>
(
(\<forall> (photo::((int list) list)) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) = 89) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 77) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r_id565::int. (((0 <= r_id565) & (r_id565 < n)) \<longrightarrow> ((Zlength (Znth r_id565 photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id566::int. (((0 <= r_id566) & (r_id566 < n)) \<longrightarrow> (\<forall> c_id567::int. (((0 <= c_id567) & (c_id567 < m)) \<longrightarrow> (((((((Znth c_id567 (Znth r_id566 photo default__List_Z) 0) = 67) | ((Znth c_id567 (Znth r_id566 photo default__List_Z) 0) = 77)) | ((Znth c_id567 (Znth r_id566 photo default__List_Z) 0) = 89)) | ((Znth c_id567 (Znth r_id566 photo default__List_Z) 0) = 87)) | ((Znth c_id567 (Znth r_id566 photo default__List_Z) 0) = 71)) | ((Znth c_id567 (Znth r_id566 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k_id568::int. (((0 <= k_id568) & (k_id568 < i)) \<longrightarrow> ((((Znth k_id568 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id568 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id568 (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out::bool.
  \<lceil>(Spec photo out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      ((i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id570::int. (((0 <= r_id570) & (r_id570 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id570 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id570 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id570 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id570 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id570 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id570 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  \<lceil>(i < (n * m))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength photo))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id573::int. (((0 <= r_id573) & (r_id573 < n)) \<longrightarrow> ((Zlength (Znth r_id573 photo default__List_Z)) = m)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id574::int. (((0 <= r_id574) & (r_id574 < n)) \<longrightarrow> (\<forall> c_id575::int. (((0 <= c_id575) & (c_id575 < m)) \<longrightarrow> (((((((Znth c_id575 (Znth r_id574 photo default__List_Z) 0) = 67) | ((Znth c_id575 (Znth r_id574 photo default__List_Z) 0) = 77)) | ((Znth c_id575 (Znth r_id574 photo default__List_Z) 0) = 89)) | ((Znth c_id575 (Znth r_id574 photo default__List_Z) 0) = 87)) | ((Znth c_id575 (Znth r_id574 photo default__List_Z) 0) = 71)) | ((Znth c_id575 (Znth r_id574 photo default__List_Z) 0) = 66))))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (concat photo :: (int list))) = (n * m))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n * m))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id576::int. (((0 <= k_id576) & (k_id576 < i)) \<longrightarrow> ((((Znth k_id576 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id576 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id576 (concat photo :: (int list)) 0) ~= 89))))\<rceil>\<^sub>p
  &&  (store_char (px + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (concat photo :: (int list)) 0))
  ** (CharArray.missing_i px i (0::int) (n * m) (concat photo :: (int list)))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id578::int. (((0 <= r_id578) & (r_id578 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id578 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id578 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id578 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id578 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id578 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id578 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  \<lceil>((Znth i (concat photo :: (int list)) 0) ~= 67)\<rceil>\<^sub>p &&
  \<lceil>(i < (n * m))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength photo))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id581::int. (((0 <= r_id581) & (r_id581 < n)) \<longrightarrow> ((Zlength (Znth r_id581 photo default__List_Z)) = m)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id582::int. (((0 <= r_id582) & (r_id582 < n)) \<longrightarrow> (\<forall> c_id583::int. (((0 <= c_id583) & (c_id583 < m)) \<longrightarrow> (((((((Znth c_id583 (Znth r_id582 photo default__List_Z) 0) = 67) | ((Znth c_id583 (Znth r_id582 photo default__List_Z) 0) = 77)) | ((Znth c_id583 (Znth r_id582 photo default__List_Z) 0) = 89)) | ((Znth c_id583 (Znth r_id582 photo default__List_Z) 0) = 87)) | ((Znth c_id583 (Znth r_id582 photo default__List_Z) 0) = 71)) | ((Znth c_id583 (Znth r_id582 photo default__List_Z) 0) = 66))))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (concat photo :: (int list))) = (n * m))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n * m))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id584::int. (((0 <= k_id584) & (k_id584 < i)) \<longrightarrow> ((((Znth k_id584 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id584 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id584 (concat photo :: (int list)) 0) ~= 89))))\<rceil>\<^sub>p
  &&  (store_char (px + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (concat photo :: (int list)) 0))
  ** (CharArray.missing_i px i (0::int) (n * m) (concat photo :: (int list)))))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) (i::int) default__List_Z.
      (((Znth i (concat photo :: (int list)) 0) ~= 77) \<longrightarrow>
      ((Znth i (concat photo :: (int list)) 0) ~= 67) \<longrightarrow>
      (i < (n * m)) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id586::int. (((0 <= r_id586) & (r_id586 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id586 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id586 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id586 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id586 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id586 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id586 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  \<lceil>((Znth i (concat photo :: (int list)) 0) ~= 77)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (concat photo :: (int list)) 0) ~= 67)\<rceil>\<^sub>p &&
  \<lceil>(i < (n * m))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength photo))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id589::int. (((0 <= r_id589) & (r_id589 < n)) \<longrightarrow> ((Zlength (Znth r_id589 photo default__List_Z)) = m)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id590::int. (((0 <= r_id590) & (r_id590 < n)) \<longrightarrow> (\<forall> c_id591::int. (((0 <= c_id591) & (c_id591 < m)) \<longrightarrow> (((((((Znth c_id591 (Znth r_id590 photo default__List_Z) 0) = 67) | ((Znth c_id591 (Znth r_id590 photo default__List_Z) 0) = 77)) | ((Znth c_id591 (Znth r_id590 photo default__List_Z) 0) = 89)) | ((Znth c_id591 (Znth r_id590 photo default__List_Z) 0) = 87)) | ((Znth c_id591 (Znth r_id590 photo default__List_Z) 0) = 71)) | ((Znth c_id591 (Znth r_id590 photo default__List_Z) 0) = 66))))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (concat photo :: (int list))) = (n * m))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n * m))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id592::int. (((0 <= k_id592) & (k_id592 < i)) \<longrightarrow> ((((Znth k_id592 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id592 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id592 (concat photo :: (int list)) 0) ~= 89))))\<rceil>\<^sub>p
  &&  (store_char (px + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (concat photo :: (int list)) 0))
  ** (CharArray.missing_i px i (0::int) (n * m) (concat photo :: (int list)))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "SolverReturnBridge", "Spec", "concat", "CharArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P005_707A_brains_photos_goal_Operations 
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
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_return_wit_4: "solver_return_wit_4"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"

end
