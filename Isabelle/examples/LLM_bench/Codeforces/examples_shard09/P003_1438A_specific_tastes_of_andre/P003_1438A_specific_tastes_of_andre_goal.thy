theory P003_1438A_specific_tastes_of_andre_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P003_1438A_specific_tastes_of_andre_lib"
begin

named_theorems P003_1438A_specific_tastes_of_andre_goal_vc_proofs "Primary VC proofs"

locale P003_1438A_specific_tastes_of_andre_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (IntArray.undef_full out n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  (IntArray.seg out (0::int) (i + 1) (written @ ((1::int) # ([] :: int list))))
  ** (IntArray.undef_seg out (i + 1) n)
  ** (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  (IntArray.seg out (0::int) (i + 1) (written @ ((1::int) # ([] :: int list))))
  ** (IntArray.undef_seg out (i + 1) n)
  ** (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      ((  (IntArray.undef_full out n)) |-- (  EX written::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength written) = 0)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k written 0) = 1)))\<rceil>\<^sub>p
  &&  (IntArray.seg out (0::int) (0::int) written)
  ** (IntArray.undef_seg out (0::int) n)))))) \<or>
(
(\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id400::int. (((0 <= k_id400) & (k_id400 < 0)) \<longrightarrow> ((Znth k_id400 ([] :: int list) 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength ([] :: int list)) = 0)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k ([] :: int list) 0) = 1)))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      ((Zlength ([] :: int list)) = 0)))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  (IntArray.seg out (0::int) (i + 1) (written @ ((1::int) # ([] :: int list))))
  ** (IntArray.undef_seg out (i + 1) n)) |-- (  EX written_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength written_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id403::int. (((0 <= k_id403) & (k_id403 < (i + 1))) \<longrightarrow> ((Znth k_id403 written_2 0) = 1)))\<rceil>\<^sub>p
  &&  (IntArray.seg out (0::int) (i + 1) written_2)
  ** (IntArray.undef_seg out (i + 1) n)))))) \<or>
(
(\<forall> (n::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k_id404::int. (((0 <= k_id404) & (k_id404 < i)) \<longrightarrow> ((Znth k_id404 written 0) = 1))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id405::int. (((0 <= k_id405) & (k_id405 < (i + 1))) \<longrightarrow> ((Znth k_id405 (written @ ((1::int) # ([] :: int list))) 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (written @ ((1::int) # ([] :: int list)))) = (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      (\<forall> k_id407::int. (((0 <= k_id407) & (k_id407 < (i + 1))) \<longrightarrow> ((Znth k_id407 (written @ ((1::int) # ([] :: int list))) 0) = 1)))))"

abbreviation solver_entail_wit_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (n::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((Zlength (written @ ((1::int) # ([] :: int list)))) = (i + 1))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  EX out_spec::(int list).
  \<lceil>(Spec n out_spec)\<rceil>\<^sub>p
  &&  (IntArray.full out n out_spec)))))) \<or>
(
(\<forall> (n::int) (written::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k_id410::int. (((0 <= k_id410) & (k_id410 < i)) \<longrightarrow> ((Znth k_id410 written 0) = 1))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n written)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (written::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      (Spec n written)))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength written) = i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id413::int. (((0 <= k_id413) & (k_id413 < i)) \<longrightarrow> ((Znth k_id413 written 0) = 1)))\<rceil>\<^sub>p
  &&  ((out + (i * sizeof(INT))) # INT |->_)
  ** (IntArray.undef_seg out (i + 1) n)
  ** (IntArray.seg out (0::int) i written)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.full", "Spec", "IntArray.undef_seg", "IntArray.seg", "Zlength", "IntArray.undef_full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P003_1438A_specific_tastes_of_andre_goal_Operations 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"

end
