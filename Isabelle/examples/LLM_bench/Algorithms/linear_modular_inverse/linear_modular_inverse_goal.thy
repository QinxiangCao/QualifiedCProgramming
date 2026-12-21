theory linear_modular_inverse_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "linear_modular_inverse_lib"
begin

named_theorems linear_modular_inverse_goal_vc_proofs "Primary VC proofs"

locale linear_modular_inverse_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation linear_modular_inverse_safety_wit_1 :: "bool" where
  "linear_modular_inverse_safety_wit_1 \<equiv>
    (\<forall> (p::int) (inverse::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''inverse'') # PTR |-> inverse)
  ** (IntArray.undef_seg inverse (1::int) p)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation linear_modular_inverse_safety_wit_2 :: "bool" where
  "linear_modular_inverse_safety_wit_2 \<equiv>
    (\<forall> (p::int) (inverse::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''inverse'') # PTR |-> inverse)
  ** (IntArray.undef_seg inverse (1::int) p)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation linear_modular_inverse_safety_wit_3 :: "bool" where
  "linear_modular_inverse_safety_wit_3 \<equiv>
    (\<forall> (p::int) (inverse::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((inverse + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> 1)
  ** (IntArray.undef_seg inverse ((1::int) + 1) p)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''inverse'') # PTR |-> inverse)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation linear_modular_inverse_safety_wit_4 :: "bool" where
  "linear_modular_inverse_safety_wit_4 \<equiv>
    (\<forall> (p::int) (inverse::int) (values::(int list)) (i::int).
      ((i < p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''quotient'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''inverse'') # PTR |-> inverse)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.seg inverse (1::int) i values)
  ** (IntArray.undef_seg inverse i p)) |-- (  \<lceil>((p ~= (INT_MIN)) | (i ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p))))"

abbreviation linear_modular_inverse_safety_wit_5 :: "bool" where
  "linear_modular_inverse_safety_wit_5 \<equiv>
    (\<forall> (p::int) (inverse::int) (values::(int list)) (i::int).
      ((i < p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''remainder'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''quotient'') # INT |-> (p \<div> i))
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''inverse'') # PTR |-> inverse)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.seg inverse (1::int) i values)
  ** (IntArray.undef_seg inverse i p)) |-- (  \<lceil>((p ~= (INT_MIN)) | (i ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p))))"

abbreviation linear_modular_inverse_safety_wit_6 :: "bool" where
  "linear_modular_inverse_safety_wit_6 \<equiv>
    (\<forall> (p::int) (inverse::int) (values::(int list)) (i::int) (quotient::int) (remainder::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i < p) \<longrightarrow>
      (quotient = (p \<div> i)) \<longrightarrow>
      (remainder = (p % i)) \<longrightarrow>
      (1 <= remainder) \<longrightarrow>
      (remainder < i) \<longrightarrow>
      (0 < (p - quotient)) \<longrightarrow>
      ((p - quotient) < p) \<longrightarrow>
      (0 < (Znth (remainder - 1) values 0)) \<longrightarrow>
      ((Znth (remainder - 1) values 0) < p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  (IntArray.seg inverse (1::int) i values)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''inverse'') # PTR |-> inverse)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''quotient'') # INT |-> quotient)
  ** ((cenv_variable_address qcp_selected_env ''remainder'') # INT |-> remainder)
  ** (IntArray.undef_seg inverse i p)) |-- (  \<lceil>((((p - quotient) * (Znth (remainder - 1) values 0)) ~= (INT_MIN)) | (p ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(p ~= 0)\<rceil>\<^sub>p))))"

abbreviation linear_modular_inverse_safety_wit_7 :: "bool" where
  "linear_modular_inverse_safety_wit_7 \<equiv>
    (\<forall> (p::int) (inverse::int) (values::(int list)) (i::int) (quotient::int) (remainder::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i < p) \<longrightarrow>
      (quotient = (p \<div> i)) \<longrightarrow>
      (remainder = (p % i)) \<longrightarrow>
      (1 <= remainder) \<longrightarrow>
      (remainder < i) \<longrightarrow>
      (0 < (p - quotient)) \<longrightarrow>
      ((p - quotient) < p) \<longrightarrow>
      (0 < (Znth (remainder - 1) values 0)) \<longrightarrow>
      ((Znth (remainder - 1) values 0) < p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  (IntArray.seg inverse (1::int) i values)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''inverse'') # PTR |-> inverse)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''quotient'') # INT |-> quotient)
  ** ((cenv_variable_address qcp_selected_env ''remainder'') # INT |-> remainder)
  ** (IntArray.undef_seg inverse i p)) |-- (  \<lceil>(((p - quotient) * (Znth (remainder - 1) values 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((p - quotient) * (Znth (remainder - 1) values 0)))\<rceil>\<^sub>p))))"

abbreviation linear_modular_inverse_safety_wit_8 :: "bool" where
  "linear_modular_inverse_safety_wit_8 \<equiv>
    (\<forall> (p::int) (inverse::int) (values::(int list)) (i::int) (quotient::int) (remainder::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i < p) \<longrightarrow>
      (quotient = (p \<div> i)) \<longrightarrow>
      (remainder = (p % i)) \<longrightarrow>
      (1 <= remainder) \<longrightarrow>
      (remainder < i) \<longrightarrow>
      (0 < (p - quotient)) \<longrightarrow>
      ((p - quotient) < p) \<longrightarrow>
      (0 < (Znth (remainder - 1) values 0)) \<longrightarrow>
      ((Znth (remainder - 1) values 0) < p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''inverse'') # PTR |-> inverse)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''quotient'') # INT |-> quotient)
  ** ((cenv_variable_address qcp_selected_env ''remainder'') # INT |-> remainder)
  ** (IntArray.seg inverse (1::int) i values)
  ** (IntArray.undef_seg inverse i p)) |-- (  \<lceil>((p - quotient) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (p - quotient))\<rceil>\<^sub>p))))"

abbreviation linear_modular_inverse_safety_wit_9 :: "bool" where
  "linear_modular_inverse_safety_wit_9 \<equiv>
    (\<forall> (p::int) (inverse::int) (values::(int list)) (i::int) (quotient::int) (remainder::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i < p) \<longrightarrow>
      (quotient = (p \<div> i)) \<longrightarrow>
      (remainder = (p % i)) \<longrightarrow>
      (1 <= remainder) \<longrightarrow>
      (remainder < i) \<longrightarrow>
      (0 < (p - quotient)) \<longrightarrow>
      ((p - quotient) < p) \<longrightarrow>
      (0 < (Znth (remainder - 1) values 0)) \<longrightarrow>
      ((Znth (remainder - 1) values 0) < p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  (IntArray.seg inverse (1::int) (i + 1) (values @ ((((p - quotient) * (Znth (remainder - 1) values 0)) % p) # ([] :: int list))))
  ** (IntArray.undef_seg inverse (i + 1) p)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''inverse'') # PTR |-> inverse)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation linear_modular_inverse_safety_wit_10 :: "bool" where
  "linear_modular_inverse_safety_wit_10 \<equiv>
    (\<forall> (p::int) (inverse::int) (values::(int list)) (i::int) (quotient::int) (remainder::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i < p) \<longrightarrow>
      (quotient = (p \<div> i)) \<longrightarrow>
      (remainder = (p % i)) \<longrightarrow>
      (1 <= remainder) \<longrightarrow>
      (remainder < i) \<longrightarrow>
      (0 < (p - quotient)) \<longrightarrow>
      ((p - quotient) < p) \<longrightarrow>
      (0 < (Znth (remainder - 1) values 0)) \<longrightarrow>
      ((Znth (remainder - 1) values 0) < p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  (IntArray.seg inverse (1::int) (i + 1) (values @ ((((p - quotient) * (Znth (remainder - 1) values 0)) % p) # ([] :: int list))))
  ** (IntArray.undef_seg inverse (i + 1) p)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''inverse'') # PTR |-> inverse)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation linear_modular_inverse_entail_wit_1 :: "bool" where
  "linear_modular_inverse_entail_wit_1 \<equiv>
    (
(\<forall> (p::int) (inverse::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      ((  ((inverse + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> 1)
  ** (IntArray.undef_seg inverse ((1::int) + 1) p)) |-- (  EX values::(int list).
  \<lceil>(PrimeForLinearInverse p)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= 46340)\<rceil>\<^sub>p &&
  \<lceil>((2::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>((Zlength values) = (2 - 1))\<rceil>\<^sub>p &&
  \<lceil>(ModularInversePrefix p (2::int) values)\<rceil>\<^sub>p
  &&  (IntArray.seg inverse (1::int) (2::int) values)
  ** (IntArray.undef_seg inverse (2::int) p)))))) \<or>
(
(\<forall> (p::int) (inverse::int).
      ((1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      ((  ((inverse + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> 1)) |-- (  EX values::(int list).
  \<lceil>(PrimeForLinearInverse p)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= 46340)\<rceil>\<^sub>p &&
  \<lceil>((2::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>((Zlength values) = (2 - 1))\<rceil>\<^sub>p &&
  \<lceil>(ModularInversePrefix p (2::int) values)\<rceil>\<^sub>p
  &&  (IntArray.seg inverse (1::int) (2::int) values))))))"

abbreviation linear_modular_inverse_entail_wit_2 :: "bool" where
  "linear_modular_inverse_entail_wit_2 \<equiv>
    (
(\<forall> (p::int) (inverse::int) (values::(int list)) (i::int).
      ((i < p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  (IntArray.seg inverse (1::int) i values)
  ** (IntArray.undef_seg inverse i p)) |-- (  EX values_2::(int list).
  \<lceil>(PrimeForLinearInverse p)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= 46340)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < p)\<rceil>\<^sub>p &&
  \<lceil>((p \<div> i) = (p \<div> i))\<rceil>\<^sub>p &&
  \<lceil>((p % i) = (p % i))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (p % i))\<rceil>\<^sub>p &&
  \<lceil>((p % i) < i)\<rceil>\<^sub>p &&
  \<lceil>(0 < (p - (p \<div> i)))\<rceil>\<^sub>p &&
  \<lceil>((p - (p \<div> i)) < p)\<rceil>\<^sub>p &&
  \<lceil>(0 < (Znth ((p % i) - 1) values_2 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((p % i) - 1) values_2 0) < p)\<rceil>\<^sub>p &&
  \<lceil>((Zlength values_2) = (i - 1))\<rceil>\<^sub>p &&
  \<lceil>(ModularInversePrefix p i values_2)\<rceil>\<^sub>p
  &&  (IntArray.seg inverse (1::int) i values_2)
  ** (IntArray.undef_seg inverse i p)))))) \<or>
(
(\<forall> (p::int) (values::(int list)) (i::int).
      ((i < p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Znth ((p % i) - 1) values 0) < p)\<rceil>\<^sub>p &&
  \<lceil>(0 < (Znth ((p % i) - 1) values 0))\<rceil>\<^sub>p &&
  \<lceil>((p - (p \<div> i)) < p)\<rceil>\<^sub>p &&
  \<lceil>(0 < (p - (p \<div> i)))\<rceil>\<^sub>p &&
  \<lceil>((p % i) < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (p % i))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation linear_modular_inverse_entail_wit_2_split_goal_1 :: "bool" where
  "linear_modular_inverse_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (p::int) (values::(int list)) (i::int).
      ((i < p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((Znth ((p % i) - 1) values 0) < p)))"

abbreviation linear_modular_inverse_entail_wit_2_split_goal_2 :: "bool" where
  "linear_modular_inverse_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (p::int) (values::(int list)) (i::int).
      ((i < p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      (0 < (Znth ((p % i) - 1) values 0))))"

abbreviation linear_modular_inverse_entail_wit_2_split_goal_3 :: "bool" where
  "linear_modular_inverse_entail_wit_2_split_goal_3 \<equiv>
    (\<forall> (p::int) (values::(int list)) (i::int).
      ((i < p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((p - (p \<div> i)) < p)))"

abbreviation linear_modular_inverse_entail_wit_2_split_goal_4 :: "bool" where
  "linear_modular_inverse_entail_wit_2_split_goal_4 \<equiv>
    (\<forall> (p::int) (values::(int list)) (i::int).
      ((i < p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      (0 < (p - (p \<div> i)))))"

abbreviation linear_modular_inverse_entail_wit_2_split_goal_5 :: "bool" where
  "linear_modular_inverse_entail_wit_2_split_goal_5 \<equiv>
    (\<forall> (p::int) (values::(int list)) (i::int).
      ((i < p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((p % i) < i)))"

abbreviation linear_modular_inverse_entail_wit_2_split_goal_6 :: "bool" where
  "linear_modular_inverse_entail_wit_2_split_goal_6 \<equiv>
    (\<forall> (p::int) (values::(int list)) (i::int).
      ((i < p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      (1 <= (p % i))))"

abbreviation linear_modular_inverse_entail_wit_3 :: "bool" where
  "linear_modular_inverse_entail_wit_3 \<equiv>
    (
(\<forall> (p::int) (inverse::int) (values::(int list)) (i::int) (quotient::int) (remainder::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i < p) \<longrightarrow>
      (quotient = (p \<div> i)) \<longrightarrow>
      (remainder = (p % i)) \<longrightarrow>
      (1 <= remainder) \<longrightarrow>
      (remainder < i) \<longrightarrow>
      (0 < (p - quotient)) \<longrightarrow>
      ((p - quotient) < p) \<longrightarrow>
      (0 < (Znth (remainder - 1) values 0)) \<longrightarrow>
      ((Znth (remainder - 1) values 0) < p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  (IntArray.seg inverse (1::int) (i + 1) (values @ ((((p - quotient) * (Znth (remainder - 1) values 0)) % p) # ([] :: int list))))
  ** (IntArray.undef_seg inverse (i + 1) p)) |-- (  EX values_2::(int list).
  \<lceil>(PrimeForLinearInverse p)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= 46340)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= p)\<rceil>\<^sub>p &&
  \<lceil>((Zlength values_2) = ((i + 1) - 1))\<rceil>\<^sub>p &&
  \<lceil>(ModularInversePrefix p (i + 1) values_2)\<rceil>\<^sub>p
  &&  (IntArray.seg inverse (1::int) (i + 1) values_2)
  ** (IntArray.undef_seg inverse (i + 1) p)))))) \<or>
(
(\<forall> (p::int) (values::(int list)) (i::int) (quotient::int) (remainder::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i < p) \<longrightarrow>
      (quotient = (p \<div> i)) \<longrightarrow>
      (remainder = (p % i)) \<longrightarrow>
      (1 <= remainder) \<longrightarrow>
      (remainder < i) \<longrightarrow>
      (0 < (p - quotient)) \<longrightarrow>
      ((p - quotient) < p) \<longrightarrow>
      (0 < (Znth (remainder - 1) values 0)) \<longrightarrow>
      ((Znth (remainder - 1) values 0) < p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularInversePrefix p (i + 1) (values @ ((((p - (p \<div> i)) * (Znth ((p % i) - 1) values 0)) % p) # ([] :: int list))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (values @ ((((p - (p \<div> i)) * (Znth ((p % i) - 1) values 0)) % p) # ([] :: int list)))) = ((i + 1) - 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation linear_modular_inverse_entail_wit_3_split_goal_1 :: "bool" where
  "linear_modular_inverse_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (p::int) (values::(int list)) (i::int) (quotient::int) (remainder::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i < p) \<longrightarrow>
      (quotient = (p \<div> i)) \<longrightarrow>
      (remainder = (p % i)) \<longrightarrow>
      (1 <= remainder) \<longrightarrow>
      (remainder < i) \<longrightarrow>
      (0 < (p - quotient)) \<longrightarrow>
      ((p - quotient) < p) \<longrightarrow>
      (0 < (Znth (remainder - 1) values 0)) \<longrightarrow>
      ((Znth (remainder - 1) values 0) < p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      (ModularInversePrefix p (i + 1) (values @ ((((p - (p \<div> i)) * (Znth ((p % i) - 1) values 0)) % p) # ([] :: int list))))))"

abbreviation linear_modular_inverse_entail_wit_3_split_goal_2 :: "bool" where
  "linear_modular_inverse_entail_wit_3_split_goal_2 \<equiv>
    (\<forall> (p::int) (values::(int list)) (i::int) (quotient::int) (remainder::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i < p) \<longrightarrow>
      (quotient = (p \<div> i)) \<longrightarrow>
      (remainder = (p % i)) \<longrightarrow>
      (1 <= remainder) \<longrightarrow>
      (remainder < i) \<longrightarrow>
      (0 < (p - quotient)) \<longrightarrow>
      ((p - quotient) < p) \<longrightarrow>
      (0 < (Znth (remainder - 1) values 0)) \<longrightarrow>
      ((Znth (remainder - 1) values 0) < p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((Zlength (values @ ((((p - (p \<div> i)) * (Znth ((p % i) - 1) values 0)) % p) # ([] :: int list)))) = ((i + 1) - 1))))"

abbreviation linear_modular_inverse_return_wit_1 :: "bool" where
  "linear_modular_inverse_return_wit_1 \<equiv>
    (
(\<forall> (p::int) (inverse::int) (values::(int list)) (i::int).
      ((i >= p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  (IntArray.seg inverse (1::int) i values)
  ** (IntArray.undef_seg inverse i p)) |-- (  EX values_2::(int list).
  \<lceil>(ModularInversePrefix p p values_2)\<rceil>\<^sub>p
  &&  (IntArray.seg inverse (1::int) p values_2)))))) \<or>
(
(\<forall> (p::int) (inverse::int) (values::(int list)) (i::int).
      ((i >= p) \<longrightarrow>
      (PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  (IntArray.seg inverse (1::int) i values)) |-- (  EX values_2::(int list).
  \<lceil>(ModularInversePrefix p p values_2)\<rceil>\<^sub>p
  &&  (IntArray.seg inverse (1::int) p values_2))))))"

abbreviation linear_modular_inverse_partial_solve_wit_1 :: "bool" where
  "linear_modular_inverse_partial_solve_wit_1 \<equiv>
    (\<forall> (p::int) (inverse::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      ((  (IntArray.undef_seg inverse (1::int) p)) |-- (  \<lceil>(PrimeForLinearInverse p)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= 46340)\<rceil>\<^sub>p
  &&  ((inverse + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg inverse ((1::int) + 1) p)))))"

abbreviation linear_modular_inverse_partial_solve_wit_2 :: "bool" where
  "linear_modular_inverse_partial_solve_wit_2 \<equiv>
    (\<forall> (p::int) (inverse::int) (values::(int list)) (i::int) (quotient::int) (remainder::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i < p) \<longrightarrow>
      (quotient = (p \<div> i)) \<longrightarrow>
      (remainder = (p % i)) \<longrightarrow>
      (1 <= remainder) \<longrightarrow>
      (remainder < i) \<longrightarrow>
      (0 < (p - quotient)) \<longrightarrow>
      ((p - quotient) < p) \<longrightarrow>
      (0 < (Znth (remainder - 1) values 0)) \<longrightarrow>
      ((Znth (remainder - 1) values 0) < p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  (IntArray.seg inverse (1::int) i values)
  ** (IntArray.undef_seg inverse i p)) |-- (  \<lceil>(PrimeForLinearInverse p)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= 46340)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < p)\<rceil>\<^sub>p &&
  \<lceil>(quotient = (p \<div> i))\<rceil>\<^sub>p &&
  \<lceil>(remainder = (p % i))\<rceil>\<^sub>p &&
  \<lceil>(1 <= remainder)\<rceil>\<^sub>p &&
  \<lceil>(remainder < i)\<rceil>\<^sub>p &&
  \<lceil>(0 < (p - quotient))\<rceil>\<^sub>p &&
  \<lceil>((p - quotient) < p)\<rceil>\<^sub>p &&
  \<lceil>(0 < (Znth (remainder - 1) values 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (remainder - 1) values 0) < p)\<rceil>\<^sub>p &&
  \<lceil>((Zlength values) = (i - 1))\<rceil>\<^sub>p &&
  \<lceil>(ModularInversePrefix p i values)\<rceil>\<^sub>p
  &&  ((inverse + (remainder * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (remainder - 1) values 0))
  ** (IntArray.missing_i inverse remainder (1::int) i values)
  ** (IntArray.undef_seg inverse i p)))))"

abbreviation linear_modular_inverse_partial_solve_wit_3 :: "bool" where
  "linear_modular_inverse_partial_solve_wit_3 \<equiv>
    (\<forall> (p::int) (inverse::int) (values::(int list)) (i::int) (quotient::int) (remainder::int).
      ((PrimeForLinearInverse p) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= 46340) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i < p) \<longrightarrow>
      (quotient = (p \<div> i)) \<longrightarrow>
      (remainder = (p % i)) \<longrightarrow>
      (1 <= remainder) \<longrightarrow>
      (remainder < i) \<longrightarrow>
      (0 < (p - quotient)) \<longrightarrow>
      ((p - quotient) < p) \<longrightarrow>
      (0 < (Znth (remainder - 1) values 0)) \<longrightarrow>
      ((Znth (remainder - 1) values 0) < p) \<longrightarrow>
      ((Zlength values) = (i - 1)) \<longrightarrow>
      (ModularInversePrefix p i values) \<longrightarrow>
      ((  (IntArray.seg inverse (1::int) i values)
  ** (IntArray.undef_seg inverse i p)) |-- (  \<lceil>(PrimeForLinearInverse p)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= 46340)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < p)\<rceil>\<^sub>p &&
  \<lceil>(quotient = (p \<div> i))\<rceil>\<^sub>p &&
  \<lceil>(remainder = (p % i))\<rceil>\<^sub>p &&
  \<lceil>(1 <= remainder)\<rceil>\<^sub>p &&
  \<lceil>(remainder < i)\<rceil>\<^sub>p &&
  \<lceil>(0 < (p - quotient))\<rceil>\<^sub>p &&
  \<lceil>((p - quotient) < p)\<rceil>\<^sub>p &&
  \<lceil>(0 < (Znth (remainder - 1) values 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (remainder - 1) values 0) < p)\<rceil>\<^sub>p &&
  \<lceil>((Zlength values) = (i - 1))\<rceil>\<^sub>p &&
  \<lceil>(ModularInversePrefix p i values)\<rceil>\<^sub>p
  &&  ((inverse + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg inverse (i + 1) p)
  ** (IntArray.seg inverse (1::int) i values)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "INT_MIN", "INT_MAX", "IntArray.seg", "ModularInversePrefix", "Zlength", "IntArray.undef_seg", "PrimeForLinearInverse"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + linear_modular_inverse_goal_Operations 
+
  assumes proof_of_linear_modular_inverse_safety_wit_1: "linear_modular_inverse_safety_wit_1"
  and proof_of_linear_modular_inverse_safety_wit_2: "linear_modular_inverse_safety_wit_2"
  and proof_of_linear_modular_inverse_safety_wit_3: "linear_modular_inverse_safety_wit_3"
  and proof_of_linear_modular_inverse_safety_wit_4: "linear_modular_inverse_safety_wit_4"
  and proof_of_linear_modular_inverse_safety_wit_5: "linear_modular_inverse_safety_wit_5"
  and proof_of_linear_modular_inverse_safety_wit_6: "linear_modular_inverse_safety_wit_6"
  and proof_of_linear_modular_inverse_safety_wit_7: "linear_modular_inverse_safety_wit_7"
  and proof_of_linear_modular_inverse_safety_wit_8: "linear_modular_inverse_safety_wit_8"
  and proof_of_linear_modular_inverse_safety_wit_9: "linear_modular_inverse_safety_wit_9"
  and proof_of_linear_modular_inverse_safety_wit_10: "linear_modular_inverse_safety_wit_10"
  and proof_of_linear_modular_inverse_entail_wit_1: "linear_modular_inverse_entail_wit_1"
  and proof_of_linear_modular_inverse_entail_wit_2: "linear_modular_inverse_entail_wit_2"
  and proof_of_linear_modular_inverse_entail_wit_3: "linear_modular_inverse_entail_wit_3"
  and proof_of_linear_modular_inverse_return_wit_1: "linear_modular_inverse_return_wit_1"
  and proof_of_linear_modular_inverse_partial_solve_wit_1: "linear_modular_inverse_partial_solve_wit_1"
  and proof_of_linear_modular_inverse_partial_solve_wit_2: "linear_modular_inverse_partial_solve_wit_2"
  and proof_of_linear_modular_inverse_partial_solve_wit_3: "linear_modular_inverse_partial_solve_wit_3"

end
