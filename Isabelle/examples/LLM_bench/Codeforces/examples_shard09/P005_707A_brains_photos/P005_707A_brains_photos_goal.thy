theory P005_707A_brains_photos_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P005_707A_brains_photos_lib"
begin

named_theorems P005_707A_brains_photos_goal_vc_proofs "Primary VC proofs"

locale P005_707A_brains_photos_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (photo::((int list) list)) (px::int) (n::int) (m::int) default__List_Z.
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (n = (Zlength photo)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((Zlength (Znth i photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> i_id420::int. (((0 <= i_id420) & (i_id420 < n)) \<longrightarrow> (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> (((((((Znth j (Znth i_id420 photo default__List_Z) 0) = 67) | ((Znth j (Znth i_id420 photo default__List_Z) 0) = 77)) | ((Znth j (Znth i_id420 photo default__List_Z) 0) = 89)) | ((Znth j (Znth i_id420 photo default__List_Z) 0) = 87)) | ((Znth j (Znth i_id420 photo default__List_Z) 0) = 71)) | ((Znth j (Znth i_id420 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''px'') # PTR |-> px)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)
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
      (\<forall> r_id423::int. (((0 <= r_id423) & (r_id423 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id423 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id423 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id423 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id423 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id423 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id423 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (&(''px'') # PTR |-> px)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)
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
      (\<forall> r_id427::int. (((0 <= r_id427) & (r_id427 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id427 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id427 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id427 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id427 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id427 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id427 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** (&(''px'') # PTR |-> px)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(67 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id431::int. (((0 <= r_id431) & (r_id431 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id431 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id431 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id431 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id431 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id431 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id431 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** (&(''px'') # PTR |-> px)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(77 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id435::int. (((0 <= r_id435) & (r_id435 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id435 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id435 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id435 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id435 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id435 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id435 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** (&(''px'') # PTR |-> px)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(89 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id439::int. (((0 <= r_id439) & (r_id439 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id439 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id439 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id439 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id439 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id439 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id439 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** (&(''px'') # PTR |-> px)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id443::int. (((0 <= r_id443) & (r_id443 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id443 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id443 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id443 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id443 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id443 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id443 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** (&(''px'') # PTR |-> px)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id447::int. (((0 <= r_id447) & (r_id447 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id447 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id447 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id447 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id447 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id447 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id447 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** (&(''px'') # PTR |-> px)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id451::int. (((0 <= r_id451) & (r_id451 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id451 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id451 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id451 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id451 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id451 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id451 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (&(''px'') # PTR |-> px)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)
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
      (\<forall> r_id455::int. (((0 <= r_id455) & (r_id455 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id455 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id455 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id455 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id455 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id455 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id455 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** (&(''px'') # PTR |-> px)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id459::int. (((0 <= r_id459) & (r_id459 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id459 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id459 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id459 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id459 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id459 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id459 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))
  ** (&(''px'') # PTR |-> px)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id463::int. (((0 <= i_id463) & (i_id463 < n)) \<longrightarrow> (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> (((((((Znth j (Znth i_id463 photo default__List_Z) 0) = 67) | ((Znth j (Znth i_id463 photo default__List_Z) 0) = 77)) | ((Znth j (Znth i_id463 photo default__List_Z) 0) = 89)) | ((Znth j (Znth i_id463 photo default__List_Z) 0) = 87)) | ((Znth j (Znth i_id463 photo default__List_Z) 0) = 71)) | ((Znth j (Znth i_id463 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  \<lceil>(n = (Zlength photo))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < n)) \<longrightarrow> ((Zlength (Znth r photo default__List_Z)) = m)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id466::int. (((0 <= r_id466) & (r_id466 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id466 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id466 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id466 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id466 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id466 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id466 photo default__List_Z) 0) = 66))))))\<rceil>\<^sub>p &&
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
      (\<forall> i_id469::int. (((0 <= i_id469) & (i_id469 < n)) \<longrightarrow> ((Zlength (Znth i_id469 photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> i_id470::int. (((0 <= i_id470) & (i_id470 < n)) \<longrightarrow> (\<forall> j_id471::int. (((0 <= j_id471) & (j_id471 < m)) \<longrightarrow> (((((((Znth j_id471 (Znth i_id470 photo default__List_Z) 0) = 67) | ((Znth j_id471 (Znth i_id470 photo default__List_Z) 0) = 77)) | ((Znth j_id471 (Znth i_id470 photo default__List_Z) 0) = 89)) | ((Znth j_id471 (Znth i_id470 photo default__List_Z) 0) = 87)) | ((Znth j_id471 (Znth i_id470 photo default__List_Z) 0) = 71)) | ((Znth j_id471 (Znth i_id470 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id472::int. (((0 <= k_id472) & (k_id472 < 0)) \<longrightarrow> ((((Znth k_id472 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id472 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id472 (concat photo :: (int list)) 0) ~= 89))))\<rceil>\<^sub>p &&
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
      (\<forall> i_id474::int. (((0 <= i_id474) & (i_id474 < n)) \<longrightarrow> (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> (((((((Znth j (Znth i_id474 photo default__List_Z) 0) = 67) | ((Znth j (Znth i_id474 photo default__List_Z) 0) = 77)) | ((Znth j (Znth i_id474 photo default__List_Z) 0) = 89)) | ((Znth j (Znth i_id474 photo default__List_Z) 0) = 87)) | ((Znth j (Znth i_id474 photo default__List_Z) 0) = 71)) | ((Znth j (Znth i_id474 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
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
      (\<forall> i_id478::int. (((0 <= i_id478) & (i_id478 < n)) \<longrightarrow> (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> (((((((Znth j (Znth i_id478 photo default__List_Z) 0) = 67) | ((Znth j (Znth i_id478 photo default__List_Z) 0) = 77)) | ((Znth j (Znth i_id478 photo default__List_Z) 0) = 89)) | ((Znth j (Znth i_id478 photo default__List_Z) 0) = 87)) | ((Znth j (Znth i_id478 photo default__List_Z) 0) = 71)) | ((Znth j (Znth i_id478 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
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
      (\<forall> r_id481::int. (((0 <= r_id481) & (r_id481 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id481 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id481 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id481 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id481 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id481 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id481 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((((Znth k (concat photo :: (int list)) 0) ~= 67) & ((Znth k (concat photo :: (int list)) 0) ~= 77)) & ((Znth k (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
      ((  (CharArray.full px (n * m) (concat photo :: (int list)))) |-- (  \<lceil>(n = (Zlength photo))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id484::int. (((0 <= r_id484) & (r_id484 < n)) \<longrightarrow> ((Zlength (Znth r_id484 photo default__List_Z)) = m)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id485::int. (((0 <= r_id485) & (r_id485 < n)) \<longrightarrow> (\<forall> c_id486::int. (((0 <= c_id486) & (c_id486 < m)) \<longrightarrow> (((((((Znth c_id486 (Znth r_id485 photo default__List_Z) 0) = 67) | ((Znth c_id486 (Znth r_id485 photo default__List_Z) 0) = 77)) | ((Znth c_id486 (Znth r_id485 photo default__List_Z) 0) = 89)) | ((Znth c_id486 (Znth r_id485 photo default__List_Z) 0) = 87)) | ((Znth c_id486 (Znth r_id485 photo default__List_Z) 0) = 71)) | ((Znth c_id486 (Znth r_id485 photo default__List_Z) 0) = 66))))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (concat photo :: (int list))) = (n * m))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (n * m))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id487::int. (((0 <= k_id487) & (k_id487 < (i + 1))) \<longrightarrow> ((((Znth k_id487 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id487 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id487 (concat photo :: (int list)) 0) ~= 89))))\<rceil>\<^sub>p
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
      (\<forall> r_id489::int. (((0 <= r_id489) & (r_id489 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id489 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id489 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id489 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id489 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id489 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id489 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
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
      (\<forall> r_id492::int. (((0 <= r_id492) & (r_id492 < n)) \<longrightarrow> ((Zlength (Znth r_id492 photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id493::int. (((0 <= r_id493) & (r_id493 < n)) \<longrightarrow> (\<forall> c_id494::int. (((0 <= c_id494) & (c_id494 < m)) \<longrightarrow> (((((((Znth c_id494 (Znth r_id493 photo default__List_Z) 0) = 67) | ((Znth c_id494 (Znth r_id493 photo default__List_Z) 0) = 77)) | ((Znth c_id494 (Znth r_id493 photo default__List_Z) 0) = 89)) | ((Znth c_id494 (Znth r_id493 photo default__List_Z) 0) = 87)) | ((Znth c_id494 (Znth r_id493 photo default__List_Z) 0) = 71)) | ((Znth c_id494 (Znth r_id493 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k_id495::int. (((0 <= k_id495) & (k_id495 < i)) \<longrightarrow> ((((Znth k_id495 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id495 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id495 (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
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
      (\<forall> r_id497::int. (((0 <= r_id497) & (r_id497 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id497 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id497 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id497 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id497 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id497 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id497 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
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
      (\<forall> r_id500::int. (((0 <= r_id500) & (r_id500 < n)) \<longrightarrow> ((Zlength (Znth r_id500 photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id501::int. (((0 <= r_id501) & (r_id501 < n)) \<longrightarrow> (\<forall> c_id502::int. (((0 <= c_id502) & (c_id502 < m)) \<longrightarrow> (((((((Znth c_id502 (Znth r_id501 photo default__List_Z) 0) = 67) | ((Znth c_id502 (Znth r_id501 photo default__List_Z) 0) = 77)) | ((Znth c_id502 (Znth r_id501 photo default__List_Z) 0) = 89)) | ((Znth c_id502 (Znth r_id501 photo default__List_Z) 0) = 87)) | ((Znth c_id502 (Znth r_id501 photo default__List_Z) 0) = 71)) | ((Znth c_id502 (Znth r_id501 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k_id503::int. (((0 <= k_id503) & (k_id503 < i)) \<longrightarrow> ((((Znth k_id503 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id503 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id503 (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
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
      (\<forall> r_id505::int. (((0 <= r_id505) & (r_id505 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id505 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id505 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id505 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id505 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id505 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id505 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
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
      (\<forall> r_id508::int. (((0 <= r_id508) & (r_id508 < n)) \<longrightarrow> ((Zlength (Znth r_id508 photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id509::int. (((0 <= r_id509) & (r_id509 < n)) \<longrightarrow> (\<forall> c_id510::int. (((0 <= c_id510) & (c_id510 < m)) \<longrightarrow> (((((((Znth c_id510 (Znth r_id509 photo default__List_Z) 0) = 67) | ((Znth c_id510 (Znth r_id509 photo default__List_Z) 0) = 77)) | ((Znth c_id510 (Znth r_id509 photo default__List_Z) 0) = 89)) | ((Znth c_id510 (Znth r_id509 photo default__List_Z) 0) = 87)) | ((Znth c_id510 (Znth r_id509 photo default__List_Z) 0) = 71)) | ((Znth c_id510 (Znth r_id509 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k_id511::int. (((0 <= k_id511) & (k_id511 < i)) \<longrightarrow> ((((Znth k_id511 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id511 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id511 (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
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
      (\<forall> r_id513::int. (((0 <= r_id513) & (r_id513 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id513 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id513 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id513 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id513 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id513 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id513 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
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
      (\<forall> r_id516::int. (((0 <= r_id516) & (r_id516 < n)) \<longrightarrow> ((Zlength (Znth r_id516 photo default__List_Z)) = m))) \<longrightarrow>
      (\<forall> r_id517::int. (((0 <= r_id517) & (r_id517 < n)) \<longrightarrow> (\<forall> c_id518::int. (((0 <= c_id518) & (c_id518 < m)) \<longrightarrow> (((((((Znth c_id518 (Znth r_id517 photo default__List_Z) 0) = 67) | ((Znth c_id518 (Znth r_id517 photo default__List_Z) 0) = 77)) | ((Znth c_id518 (Znth r_id517 photo default__List_Z) 0) = 89)) | ((Znth c_id518 (Znth r_id517 photo default__List_Z) 0) = 87)) | ((Znth c_id518 (Znth r_id517 photo default__List_Z) 0) = 71)) | ((Znth c_id518 (Znth r_id517 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
      ((Zlength (concat photo :: (int list))) = (n * m)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n * m)) \<longrightarrow>
      (\<forall> k_id519::int. (((0 <= k_id519) & (k_id519 < i)) \<longrightarrow> ((((Znth k_id519 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id519 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id519 (concat photo :: (int list)) 0) ~= 89)))) \<longrightarrow>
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
      (\<forall> r_id521::int. (((0 <= r_id521) & (r_id521 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id521 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id521 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id521 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id521 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id521 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id521 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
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
  \<lceil>(\<forall> r_id524::int. (((0 <= r_id524) & (r_id524 < n)) \<longrightarrow> ((Zlength (Znth r_id524 photo default__List_Z)) = m)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id525::int. (((0 <= r_id525) & (r_id525 < n)) \<longrightarrow> (\<forall> c_id526::int. (((0 <= c_id526) & (c_id526 < m)) \<longrightarrow> (((((((Znth c_id526 (Znth r_id525 photo default__List_Z) 0) = 67) | ((Znth c_id526 (Znth r_id525 photo default__List_Z) 0) = 77)) | ((Znth c_id526 (Znth r_id525 photo default__List_Z) 0) = 89)) | ((Znth c_id526 (Znth r_id525 photo default__List_Z) 0) = 87)) | ((Znth c_id526 (Znth r_id525 photo default__List_Z) 0) = 71)) | ((Znth c_id526 (Znth r_id525 photo default__List_Z) 0) = 66))))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (concat photo :: (int list))) = (n * m))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n * m))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id527::int. (((0 <= k_id527) & (k_id527 < i)) \<longrightarrow> ((((Znth k_id527 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id527 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id527 (concat photo :: (int list)) 0) ~= 89))))\<rceil>\<^sub>p
  &&  (store_char (px + (i * sizeof(CHAR))) (Znth i (concat photo :: (int list)) 0))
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
      (\<forall> r_id529::int. (((0 <= r_id529) & (r_id529 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id529 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id529 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id529 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id529 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id529 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id529 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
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
  \<lceil>(\<forall> r_id532::int. (((0 <= r_id532) & (r_id532 < n)) \<longrightarrow> ((Zlength (Znth r_id532 photo default__List_Z)) = m)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id533::int. (((0 <= r_id533) & (r_id533 < n)) \<longrightarrow> (\<forall> c_id534::int. (((0 <= c_id534) & (c_id534 < m)) \<longrightarrow> (((((((Znth c_id534 (Znth r_id533 photo default__List_Z) 0) = 67) | ((Znth c_id534 (Znth r_id533 photo default__List_Z) 0) = 77)) | ((Znth c_id534 (Znth r_id533 photo default__List_Z) 0) = 89)) | ((Znth c_id534 (Znth r_id533 photo default__List_Z) 0) = 87)) | ((Znth c_id534 (Znth r_id533 photo default__List_Z) 0) = 71)) | ((Znth c_id534 (Znth r_id533 photo default__List_Z) 0) = 66))))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (concat photo :: (int list))) = (n * m))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n * m))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id535::int. (((0 <= k_id535) & (k_id535 < i)) \<longrightarrow> ((((Znth k_id535 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id535 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id535 (concat photo :: (int list)) 0) ~= 89))))\<rceil>\<^sub>p
  &&  (store_char (px + (i * sizeof(CHAR))) (Znth i (concat photo :: (int list)) 0))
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
      (\<forall> r_id537::int. (((0 <= r_id537) & (r_id537 < n)) \<longrightarrow> (\<forall> c::int. (((0 <= c) & (c < m)) \<longrightarrow> (((((((Znth c (Znth r_id537 photo default__List_Z) 0) = 67) | ((Znth c (Znth r_id537 photo default__List_Z) 0) = 77)) | ((Znth c (Znth r_id537 photo default__List_Z) 0) = 89)) | ((Znth c (Znth r_id537 photo default__List_Z) 0) = 87)) | ((Znth c (Znth r_id537 photo default__List_Z) 0) = 71)) | ((Znth c (Znth r_id537 photo default__List_Z) 0) = 66)))))) \<longrightarrow>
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
  \<lceil>(\<forall> r_id540::int. (((0 <= r_id540) & (r_id540 < n)) \<longrightarrow> ((Zlength (Znth r_id540 photo default__List_Z)) = m)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id541::int. (((0 <= r_id541) & (r_id541 < n)) \<longrightarrow> (\<forall> c_id542::int. (((0 <= c_id542) & (c_id542 < m)) \<longrightarrow> (((((((Znth c_id542 (Znth r_id541 photo default__List_Z) 0) = 67) | ((Znth c_id542 (Znth r_id541 photo default__List_Z) 0) = 77)) | ((Znth c_id542 (Znth r_id541 photo default__List_Z) 0) = 89)) | ((Znth c_id542 (Znth r_id541 photo default__List_Z) 0) = 87)) | ((Znth c_id542 (Znth r_id541 photo default__List_Z) 0) = 71)) | ((Znth c_id542 (Znth r_id541 photo default__List_Z) 0) = 66))))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (concat photo :: (int list))) = (n * m))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n * m))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id543::int. (((0 <= k_id543) & (k_id543 < i)) \<longrightarrow> ((((Znth k_id543 (concat photo :: (int list)) 0) ~= 67) & ((Znth k_id543 (concat photo :: (int list)) 0) ~= 77)) & ((Znth k_id543 (concat photo :: (int list)) 0) ~= 89))))\<rceil>\<^sub>p
  &&  (store_char (px + (i * sizeof(CHAR))) (Znth i (concat photo :: (int list)) 0))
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
