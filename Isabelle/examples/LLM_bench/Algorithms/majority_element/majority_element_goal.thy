theory majority_element_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "majority_element_lib"
begin

named_theorems majority_element_goal_vc_proofs "Primary VC proofs"

locale majority_element_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation majorityElement_safety_wit_1 :: "bool" where
  "majorityElement_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int).
      ((IsMajorityElement x l) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''vote'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_2 :: "bool" where
  "majorityElement_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int).
      ((IsMajorityElement x l) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_3 :: "bool" where
  "majorityElement_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int).
      ((IsMajorityElement x l) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_4 :: "bool" where
  "majorityElement_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> vote)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> candidate)
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_5 :: "bool" where
  "majorityElement_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((vote = 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> vote)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> (Znth i l 0))) |-- (  \<lceil>((vote + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (vote + 1))\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_6 :: "bool" where
  "majorityElement_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((vote = 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> vote)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> (Znth i l 0))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_7 :: "bool" where
  "majorityElement_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) ~= candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> vote)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> candidate)) |-- (  \<lceil>((vote + (-1)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (vote + (-1)))\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_8 :: "bool" where
  "majorityElement_safety_wit_8 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) = candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> vote)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> candidate)) |-- (  \<lceil>((vote + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (vote + 1))\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_9 :: "bool" where
  "majorityElement_safety_wit_9 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) = candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> vote)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> candidate)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_10 :: "bool" where
  "majorityElement_safety_wit_10 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) ~= candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> vote)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> candidate)) |-- (  \<lceil>((1::int) ~= (INT_MIN))\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_11 :: "bool" where
  "majorityElement_safety_wit_11 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) ~= candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> vote)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> candidate)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_12 :: "bool" where
  "majorityElement_safety_wit_12 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((vote = 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> (vote + 1))
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> (Znth i l 0))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_13 :: "bool" where
  "majorityElement_safety_wit_13 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((vote = 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> (vote + 1))
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> (Znth i l 0))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_14 :: "bool" where
  "majorityElement_safety_wit_14 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) = candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> (vote + 1))
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> candidate)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_15 :: "bool" where
  "majorityElement_safety_wit_15 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) = candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> (vote + 1))
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> candidate)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_16 :: "bool" where
  "majorityElement_safety_wit_16 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) ~= candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> (vote + (-1)))
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> candidate)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation majorityElement_safety_wit_17 :: "bool" where
  "majorityElement_safety_wit_17 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) ~= candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''vote'') # INT |-> (vote + (-1)))
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |-> candidate)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation majorityElement_entail_wit_1 :: "bool" where
  "majorityElement_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int).
      ((IsMajorityElement x l) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)) |-- (  EX x_2::int. EX l1::(int list). EX l2::(int list).
  \<lceil>(l = (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>(0 = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(IsMajorityElement x_2 l)\<rceil>\<^sub>p &&
  \<lceil>(MajorityOnReduced x_2 (0::int) (0::int) l2)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (x::int).
      ((IsMajorityElement x l) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      ((  TT && emp ) |-- (  EX x_2::int. EX l1::(int list). EX l2::(int list).
  \<lceil>(l = (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>(0 = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(IsMajorityElement x_2 l)\<rceil>\<^sub>p &&
  \<lceil>(MajorityOnReduced x_2 (0::int) (0::int) l2)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation majorityElement_entail_wit_2_1 :: "bool" where
  "majorityElement_entail_wit_2_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((vote = 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)) |-- (  EX x_2::int. EX l1_2::(int list). EX l2_2::(int list).
  \<lceil>(l = (l1_2 @ l2_2))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (vote + 1))\<rceil>\<^sub>p &&
  \<lceil>((vote + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(IsMajorityElement x_2 l)\<rceil>\<^sub>p &&
  \<lceil>(MajorityOnReduced x_2 (Znth i l 0) (vote + 1) l2_2)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((vote = 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  TT && emp ) |-- (  EX x_2::int.
  \<lceil>(((Zlength l1) + 1) = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((Zlength l1) + 1))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength l1) + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= (0 + 1))\<rceil>\<^sub>p &&
  \<lceil>((0 + 1) <= ((Zlength l1) + 1))\<rceil>\<^sub>p &&
  \<lceil>(IsMajorityElement x_2 (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>(MajorityOnReduced x_2 (Znth (Zlength l1) (l1 @ l2) 0) ((0::int) + 1) l2)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation majorityElement_entail_wit_2_2 :: "bool" where
  "majorityElement_entail_wit_2_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) = candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)) |-- (  EX x_2::int. EX l1_2::(int list). EX l2_2::(int list).
  \<lceil>(l = (l1_2 @ l2_2))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (vote + 1))\<rceil>\<^sub>p &&
  \<lceil>((vote + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(IsMajorityElement x_2 l)\<rceil>\<^sub>p &&
  \<lceil>(MajorityOnReduced x_2 candidate (vote + 1) l2_2)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) = candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  TT && emp ) |-- (  EX x_2::int.
  \<lceil>(((Zlength l1) + 1) = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((Zlength l1) + 1))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength l1) + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (vote + 1))\<rceil>\<^sub>p &&
  \<lceil>((vote + 1) <= ((Zlength l1) + 1))\<rceil>\<^sub>p &&
  \<lceil>(IsMajorityElement x_2 (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>(MajorityOnReduced x_2 (Znth (Zlength l1) (l1 @ l2) 0) (vote + 1) l2)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation majorityElement_entail_wit_2_3 :: "bool" where
  "majorityElement_entail_wit_2_3 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) ~= candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)) |-- (  EX x_2::int. EX l1_2::(int list). EX l2_2::(int list).
  \<lceil>(l = (l1_2 @ l2_2))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (vote + (-1)))\<rceil>\<^sub>p &&
  \<lceil>((vote + (-1)) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(IsMajorityElement x_2 l)\<rceil>\<^sub>p &&
  \<lceil>(MajorityOnReduced x_2 candidate (vote + (-1)) l2_2)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      (((Znth i l 0) ~= candidate) \<longrightarrow>
      (vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  TT && emp ) |-- (  EX x_2::int.
  \<lceil>(((Zlength l1) + 1) = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((Zlength l1) + 1))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength l1) + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (vote + (-1)))\<rceil>\<^sub>p &&
  \<lceil>((vote + (-1)) <= ((Zlength l1) + 1))\<rceil>\<^sub>p &&
  \<lceil>(IsMajorityElement x_2 (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>(MajorityOnReduced x_2 candidate (vote + (-1)) l2)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation majorityElement_return_wit_1 :: "bool" where
  "majorityElement_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((i >= numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)) |-- (  \<lceil>(IsMajorityElement candidate l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((i >= numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(IsMajorityElement candidate l)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation majorityElement_return_wit_1_split_goal_1 :: "bool" where
  "majorityElement_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((i >= numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      (IsMajorityElement candidate l)))"

abbreviation majorityElement_partial_solve_wit_1 :: "bool" where
  "majorityElement_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((vote = 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)) |-- (  \<lceil>(vote = 0)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(l = (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= vote)\<rceil>\<^sub>p &&
  \<lceil>(vote <= i)\<rceil>\<^sub>p &&
  \<lceil>(IsMajorityElement x l)\<rceil>\<^sub>p &&
  \<lceil>(MajorityOnReduced x candidate vote l2)\<rceil>\<^sub>p
  &&  ((nums + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i nums i (0::int) numsSize l)))))"

abbreviation majorityElement_partial_solve_wit_2 :: "bool" where
  "majorityElement_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((vote = 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)) |-- (  \<lceil>(vote = 0)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(l = (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= vote)\<rceil>\<^sub>p &&
  \<lceil>(vote <= i)\<rceil>\<^sub>p &&
  \<lceil>(IsMajorityElement x l)\<rceil>\<^sub>p &&
  \<lceil>(MajorityOnReduced x candidate vote l2)\<rceil>\<^sub>p
  &&  ((nums + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i nums i (0::int) numsSize l)))))"

abbreviation majorityElement_partial_solve_wit_3 :: "bool" where
  "majorityElement_partial_solve_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (x::int) (l1::(int list)) (l2::(int list)) (i::int) (vote::int) (candidate::int).
      ((vote ~= 0) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (l = (l1 @ l2)) \<longrightarrow>
      (i = (Zlength l1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= vote) \<longrightarrow>
      (vote <= i) \<longrightarrow>
      (IsMajorityElement x l) \<longrightarrow>
      (MajorityOnReduced x candidate vote l2) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)) |-- (  \<lceil>(vote ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(l = (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= vote)\<rceil>\<^sub>p &&
  \<lceil>(vote <= i)\<rceil>\<^sub>p &&
  \<lceil>(IsMajorityElement x l)\<rceil>\<^sub>p &&
  \<lceil>(MajorityOnReduced x candidate vote l2)\<rceil>\<^sub>p
  &&  ((nums + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i nums i (0::int) numsSize l)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "MajorityOnReduced", "IntArray.full", "Zlength", "IsMajorityElement"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + majority_element_goal_Operations 
+
  assumes proof_of_majorityElement_safety_wit_1: "majorityElement_safety_wit_1"
  and proof_of_majorityElement_safety_wit_2: "majorityElement_safety_wit_2"
  and proof_of_majorityElement_safety_wit_3: "majorityElement_safety_wit_3"
  and proof_of_majorityElement_safety_wit_4: "majorityElement_safety_wit_4"
  and proof_of_majorityElement_safety_wit_5: "majorityElement_safety_wit_5"
  and proof_of_majorityElement_safety_wit_6: "majorityElement_safety_wit_6"
  and proof_of_majorityElement_safety_wit_7: "majorityElement_safety_wit_7"
  and proof_of_majorityElement_safety_wit_8: "majorityElement_safety_wit_8"
  and proof_of_majorityElement_safety_wit_9: "majorityElement_safety_wit_9"
  and proof_of_majorityElement_safety_wit_10: "majorityElement_safety_wit_10"
  and proof_of_majorityElement_safety_wit_11: "majorityElement_safety_wit_11"
  and proof_of_majorityElement_safety_wit_12: "majorityElement_safety_wit_12"
  and proof_of_majorityElement_safety_wit_13: "majorityElement_safety_wit_13"
  and proof_of_majorityElement_safety_wit_14: "majorityElement_safety_wit_14"
  and proof_of_majorityElement_safety_wit_15: "majorityElement_safety_wit_15"
  and proof_of_majorityElement_safety_wit_16: "majorityElement_safety_wit_16"
  and proof_of_majorityElement_safety_wit_17: "majorityElement_safety_wit_17"
  and proof_of_majorityElement_entail_wit_1: "majorityElement_entail_wit_1"
  and proof_of_majorityElement_entail_wit_2_1: "majorityElement_entail_wit_2_1"
  and proof_of_majorityElement_entail_wit_2_2: "majorityElement_entail_wit_2_2"
  and proof_of_majorityElement_entail_wit_2_3: "majorityElement_entail_wit_2_3"
  and proof_of_majorityElement_return_wit_1: "majorityElement_return_wit_1"
  and proof_of_majorityElement_partial_solve_wit_1: "majorityElement_partial_solve_wit_1"
  and proof_of_majorityElement_partial_solve_wit_2: "majorityElement_partial_solve_wit_2"
  and proof_of_majorityElement_partial_solve_wit_3: "majorityElement_partial_solve_wit_3"

end
