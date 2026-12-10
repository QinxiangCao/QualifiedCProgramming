theory P006_867A_between_the_offices_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P006_867A_between_the_offices_lib"
begin

named_theorems P006_867A_between_the_offices_goal_vc_proofs "Primary VC proofs"

locale P006_867A_between_the_offices_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (days::(int list)) (s::int) (n::int).
      (((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((  (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (days::(int list)) (s::int) (n::int).
      (((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(83 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 83)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (days::(int list)) (s::int) (n::int).
      (((Znth 0 (days @ ((0::int) # ([] :: int list))) 0) = 83) \<longrightarrow>
      ((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>((n - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (days::(int list)) (s::int) (n::int).
      (((Znth 0 (days @ ((0::int) # ([] :: int list))) 0) = 83) \<longrightarrow>
      ((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (days::(int list)) (s::int) (n::int).
      (((Znth 0 (days @ ((0::int) # ([] :: int list))) 0) = 83) \<longrightarrow>
      ((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))
  ** (&(''n'') # INT |-> n)
  ** (&(''s'') # PTR |-> s)) |-- (  \<lceil>(70 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 70)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (days::(int list)) (s::int) (n::int).
      ((n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength days))\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id406::int. (((0 <= i_id406) & (i_id406 < n)) \<longrightarrow> (((Znth i_id406 days 0) = 83) | ((Znth i_id406 days 0) = 70))))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (days::(int list)) (n::int).
      ((n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i_id407::int. (((0 <= i_id407) & (i_id407 < n)) \<longrightarrow> (((Znth i_id407 days 0) = 83) | ((Znth i_id407 days 0) = 70)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (days::(int list)) (n::int).
      ((n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (days::(int list)) (n::int).
      ((n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (days::(int list)) (s::int) (n::int).
      (((Znth 0 (days @ ((0::int) # ([] :: int list))) 0) ~= 83) \<longrightarrow>
      ((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))) |-- (  EX answer::bool.
  \<lceil>(Spec days answer)\<rceil>\<^sub>p &&
  \<lceil>(VerdictCode answer (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (days::(int list)) (n::int).
      (((Znth 0 (days @ ((0::int) # ([] :: int list))) 0) ~= 83) \<longrightarrow>
      ((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i_id411::int. (((0 <= i_id411) & (i_id411 < n)) \<longrightarrow> (((Znth i_id411 days 0) = 83) | ((Znth i_id411 days 0) = 70)))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX answer::bool.
  \<lceil>(Spec days answer)\<rceil>\<^sub>p &&
  \<lceil>(VerdictCode answer (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (days::(int list)) (s::int) (n::int).
      (((Znth (n - 1) (days @ ((0::int) # ([] :: int list))) 0) = 70) \<longrightarrow>
      ((Znth 0 (days @ ((0::int) # ([] :: int list))) 0) = 83) \<longrightarrow>
      ((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))) |-- (  EX answer::bool.
  \<lceil>(Spec days answer)\<rceil>\<^sub>p &&
  \<lceil>(VerdictCode answer (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (days::(int list)) (n::int).
      (((Znth (n - 1) (days @ ((0::int) # ([] :: int list))) 0) = 70) \<longrightarrow>
      ((Znth 0 (days @ ((0::int) # ([] :: int list))) 0) = 83) \<longrightarrow>
      ((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i_id413::int. (((0 <= i_id413) & (i_id413 < n)) \<longrightarrow> (((Znth i_id413 days 0) = 83) | ((Znth i_id413 days 0) = 70)))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX answer::bool.
  \<lceil>(Spec days answer)\<rceil>\<^sub>p &&
  \<lceil>(VerdictCode answer (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (days::(int list)) (s::int) (n::int).
      (((Znth (n - 1) (days @ ((0::int) # ([] :: int list))) 0) ~= 70) \<longrightarrow>
      ((Znth 0 (days @ ((0::int) # ([] :: int list))) 0) = 83) \<longrightarrow>
      ((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))) |-- (  EX answer::bool.
  \<lceil>(Spec days answer)\<rceil>\<^sub>p &&
  \<lceil>(VerdictCode answer (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (days::(int list)) (n::int).
      (((Znth (n - 1) (days @ ((0::int) # ([] :: int list))) 0) ~= 70) \<longrightarrow>
      ((Znth 0 (days @ ((0::int) # ([] :: int list))) 0) = 83) \<longrightarrow>
      ((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i_id415::int. (((0 <= i_id415) & (i_id415 < n)) \<longrightarrow> (((Znth i_id415 days 0) = 83) | ((Znth i_id415 days 0) = 70)))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX answer::bool.
  \<lceil>(Spec days answer)\<rceil>\<^sub>p &&
  \<lceil>(VerdictCode answer (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (days::(int list)) (s::int) (n::int).
      (((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength days))\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id417::int. (((0 <= i_id417) & (i_id417 < n)) \<longrightarrow> (((Znth i_id417 days 0) = 83) | ((Znth i_id417 days 0) = 70))))\<rceil>\<^sub>p
  &&  (store_char (s + (0 * sizeof(CHAR))) (Znth 0 (days @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s (0::int) (0::int) (n + 1) (days @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (days::(int list)) (s::int) (n::int).
      (((Znth 0 (days @ ((0::int) # ([] :: int list))) 0) = 83) \<longrightarrow>
      ((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      ((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int)) \<longrightarrow>
      (n = (Zlength days)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i days 0) = 83) | ((Znth i days 0) = 70)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (days @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((Znth 0 (days @ ((0::int) # ([] :: int list))) 0) = 83)\<rceil>\<^sub>p &&
  \<lceil>((Znth (0::int) days (0::int) :: int) = (Znth (0::int) (days @ ((0::int) # ([] :: int list))) (0::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>((Znth (n - 1) days (0::int) :: int) = (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) (0::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength days))\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id419::int. (((0 <= i_id419) & (i_id419 < n)) \<longrightarrow> (((Znth i_id419 days 0) = 83) | ((Znth i_id419 days 0) = 70))))\<rceil>\<^sub>p
  &&  (store_char (s + ((n - 1) * sizeof(CHAR))) (Znth (n - 1) (days @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s (n - 1) (0::int) (n + 1) (days @ ((0::int) # ([] :: int list))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "VerdictCode", "Spec", "CharArray.full", "Zlength", "Znth"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P006_867A_between_the_offices_goal_Operations 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_safety_wit_5: "solver_safety_wit_5"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"

end
