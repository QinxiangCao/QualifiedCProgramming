theory P006_38A_army_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P006_38A_army_lib"
begin

named_theorems P006_38A_army_goal_vc_proofs "Primary VC proofs"

locale P006_38A_army_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (years::(int list)) (d::int) (a::int) (b::int).
      ((2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a < b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      ((  (&(''ans'') # INT |->_)
  ** (&(''d'') # PTR |-> d)
  ** (&(''a'') # INT |-> a)
  ** (&(''b'') # INT |-> b)
  ** (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (years::(int list)) (d::int) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (&(''d'') # PTR |-> d)
  ** (&(''a'') # INT |-> a)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> (ans + (Znth i ((0::int) # years) 0)))
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (years::(int list)) (d::int) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (&(''d'') # PTR |-> d)
  ** (&(''a'') # INT |-> a)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> (ans + (Znth i ((0::int) # years) 0)))
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (
(\<forall> (years::(int list)) (d::int) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (&(''d'') # PTR |-> d)
  ** (&(''a'') # INT |-> a)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))) |-- (  \<lceil>((ans + (Znth i ((0::int) # years) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ans + (Znth i ((0::int) # years) 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (years::(int list)) (d::int) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx_id411::int. (((0 <= idx_id411) & (idx_id411 < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx_id411 years 0)) & ((Znth idx_id411 years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (&(''d'') # PTR |-> d)
  ** (&(''a'') # INT |-> a)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))) |-- (  \<lceil>((ans + (Znth i ((0::int) # years) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ans + (Znth i ((0::int) # years) 0)))\<rceil>\<^sub>p)))))"

abbreviation solver_safety_wit_4_split_goal_1 :: "bool" where
  "solver_safety_wit_4_split_goal_1 \<equiv>
    (\<forall> (years::(int list)) (d::int) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (&(''d'') # PTR |-> d)
  ** (&(''a'') # INT |-> a)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))) |-- (  \<lceil>((ans + (Znth i ((0::int) # years) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4_split_goal_2 :: "bool" where
  "solver_safety_wit_4_split_goal_2 \<equiv>
    (\<forall> (years::(int list)) (d::int) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (&(''d'') # PTR |-> d)
  ** (&(''a'') # INT |-> a)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))) |-- (  \<lceil>((INT_MIN) <= (ans + (Znth i ((0::int) # years) 0)))\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (years::(int list)) (d::int) (a::int) (b::int).
      ((2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a < b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      ((  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))) |-- (  \<lceil>(2 <= ((Zlength years) + 1))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength years) + 1) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> idx_id415::int. (((0 <= idx_id415) & (idx_id415 < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx_id415 years 0)) & ((Znth idx_id415 years 0) <= 100))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= a)\<rceil>\<^sub>p &&
  \<lceil>(a <= a)\<rceil>\<^sub>p &&
  \<lceil>(a <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= ((Zlength years) + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (100 * (a - a)))\<rceil>\<^sub>p &&
  \<lceil>(Spec ((Zlength years) + 1) years a a (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))))))) \<or>
(
(\<forall> (years::(int list)) (a::int) (b::int).
      ((2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx_id416::int. (((0 <= idx_id416) & (idx_id416 < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx_id416 years 0)) & ((Znth idx_id416 years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a < b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec ((Zlength years) + 1) years a a (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (years::(int list)) (a::int) (b::int).
      ((2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a < b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a a (0::int))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (years::(int list)) (d::int) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))) |-- (  \<lceil>(2 <= ((Zlength years) + 1))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength years) + 1) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> idx_id419::int. (((0 <= idx_id419) & (idx_id419 < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx_id419 years 0)) & ((Znth idx_id419 years 0) <= 100))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= a)\<rceil>\<^sub>p &&
  \<lceil>(a <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= ((Zlength years) + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (ans + (Znth i ((0::int) # years) 0)))\<rceil>\<^sub>p &&
  \<lceil>((ans + (Znth i ((0::int) # years) 0)) <= (100 * ((i + 1) - a)))\<rceil>\<^sub>p &&
  \<lceil>(Spec ((Zlength years) + 1) years a (i + 1) (ans + (Znth i ((0::int) # years) 0)))\<rceil>\<^sub>p
  &&  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))))))) \<or>
(
(\<forall> (years::(int list)) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx_id420::int. (((0 <= idx_id420) & (idx_id420 < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx_id420 years 0)) & ((Znth idx_id420 years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec ((Zlength years) + 1) years a (i + 1) (ans + (Znth i ((0::int) # years) 0)))\<rceil>\<^sub>p &&
  \<lceil>((ans + (Znth i ((0::int) # years) 0)) <= (100 * ((i + 1) - a)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (ans + (Znth i ((0::int) # years) 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (years::(int list)) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a (i + 1) (ans + (Znth i ((0::int) # years) 0)))))"

abbreviation solver_entail_wit_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (years::(int list)) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((ans + (Znth i ((0::int) # years) 0)) <= (100 * ((i + 1) - a)))))"

abbreviation solver_entail_wit_2_split_goal_3 :: "bool" where
  "solver_entail_wit_2_split_goal_3 \<equiv>
    (\<forall> (years::(int list)) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      (0 <= (ans + (Znth i ((0::int) # years) 0)))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (years::(int list)) (d::int) (a::int) (b::int) (i::int) (ans::int).
      ((i >= b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))) |-- (  \<lceil>(Spec ((Zlength years) + 1) years a b ans)\<rceil>\<^sub>p
  &&  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))))))) \<or>
(
(\<forall> (years::(int list)) (a::int) (b::int) (i::int) (ans::int).
      ((i >= b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx_id425::int. (((0 <= idx_id425) & (idx_id425 < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx_id425 years 0)) & ((Znth idx_id425 years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec ((Zlength years) + 1) years a b ans)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (years::(int list)) (a::int) (b::int) (i::int) (ans::int).
      ((i >= b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a b ans)))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (years::(int list)) (d::int) (a::int) (b::int) (i::int) (ans::int).
      ((i < b) \<longrightarrow>
      (2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100)))) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= i) \<longrightarrow>
      (i <= b) \<longrightarrow>
      (b <= ((Zlength years) + 1)) \<longrightarrow>
      (0 <= ans) \<longrightarrow>
      (ans <= (100 * (i - a))) \<longrightarrow>
      (Spec ((Zlength years) + 1) years a i ans) \<longrightarrow>
      ((  (IntArray.full d ((Zlength years) + 1) ((0::int) # years))
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))) |-- (  \<lceil>(i < b)\<rceil>\<^sub>p &&
  \<lceil>(2 <= ((Zlength years) + 1))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength years) + 1) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> idx_id428::int. (((0 <= idx_id428) & (idx_id428 < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx_id428 years 0)) & ((Znth idx_id428 years 0) <= 100))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= a)\<rceil>\<^sub>p &&
  \<lceil>(a <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= ((Zlength years) + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (100 * (i - a)))\<rceil>\<^sub>p &&
  \<lceil>(Spec ((Zlength years) + 1) years a i ans)\<rceil>\<^sub>p
  &&  ((d + (i * sizeof(INT))) # INT |-> (Znth i ((0::int) # years) 0))
  ** (IntArray.missing_i d i (0::int) ((Zlength years) + 1) ((0::int) # years))
  ** (IntArray.undef_seg d ((Zlength years) + 1) (101::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "Spec", "IntArray.undef_seg", "IntArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P006_38A_army_goal_Operations 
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
