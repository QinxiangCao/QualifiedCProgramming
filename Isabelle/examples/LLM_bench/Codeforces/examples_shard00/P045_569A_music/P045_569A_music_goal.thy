theory P045_569A_music_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P045_569A_music_lib"
begin

named_theorems P045_569A_music_goal_vc_proofs "Primary VC proofs"

locale P045_569A_music_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (t::int) (s::int) (q::int).
      ((2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''starts'') # INT |->_)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''t'') t)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''q'') q)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (t::int) (s::int) (q::int) (s_2::int) (starts::int).
      ((s_2 < t) \<longrightarrow>
      (2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      (1 <= s_2) \<longrightarrow>
      (s_2 <= ((t - 1) * q)) \<longrightarrow>
      (0 <= starts) \<longrightarrow>
      (starts < s_2) \<longrightarrow>
      (MusicLoopInvariant t s q starts s_2) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''t'') t)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''q'') q)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s_2)
  ** ((cenv_variable_address qcp_selected_env ''starts'') # INT |-> starts)) |-- (  \<lceil>((s_2 * q) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (s_2 * q))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (t::int) (s::int) (q::int) (s_2::int) (starts::int).
      ((s_2 < t) \<longrightarrow>
      (2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      (1 <= s_2) \<longrightarrow>
      (s_2 <= ((t - 1) * q)) \<longrightarrow>
      (0 <= starts) \<longrightarrow>
      (starts < s_2) \<longrightarrow>
      (MusicLoopInvariant t s q starts s_2) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''t'') t)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''q'') q)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') (s_2 * q))
  ** ((cenv_variable_address qcp_selected_env ''starts'') # INT |-> starts)) |-- (  \<lceil>((starts + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (starts + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (t::int) (s::int) (q::int) (s_2::int) (starts::int).
      ((s_2 < t) \<longrightarrow>
      (2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      (1 <= s_2) \<longrightarrow>
      (s_2 <= ((t - 1) * q)) \<longrightarrow>
      (0 <= starts) \<longrightarrow>
      (starts < s_2) \<longrightarrow>
      (MusicLoopInvariant t s q starts s_2) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''t'') t)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''q'') q)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') (s_2 * q))
  ** ((cenv_variable_address qcp_selected_env ''starts'') # INT |-> starts)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (t::int) (s::int) (q::int).
      ((2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(2 <= q)\<rceil>\<^sub>p &&
  \<lceil>(q <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= s)\<rceil>\<^sub>p &&
  \<lceil>(s < t)\<rceil>\<^sub>p &&
  \<lceil>(t <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= s)\<rceil>\<^sub>p &&
  \<lceil>(s <= ((t - 1) * q))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 < s)\<rceil>\<^sub>p &&
  \<lceil>(MusicLoopInvariant t s q (0::int) s)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (t::int) (s::int) (q::int).
      ((2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MusicLoopInvariant t s q (0::int) s)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (t::int) (s::int) (q::int).
      ((2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      (MusicLoopInvariant t s q (0::int) s)))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (t::int) (s::int) (q::int) (s_2::int) (starts::int).
      ((s_2 < t) \<longrightarrow>
      (2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      (1 <= s_2) \<longrightarrow>
      (s_2 <= ((t - 1) * q)) \<longrightarrow>
      (0 <= starts) \<longrightarrow>
      (starts < s_2) \<longrightarrow>
      (MusicLoopInvariant t s q starts s_2) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(2 <= q)\<rceil>\<^sub>p &&
  \<lceil>(q <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= s)\<rceil>\<^sub>p &&
  \<lceil>(s < t)\<rceil>\<^sub>p &&
  \<lceil>(t <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (s_2 * q))\<rceil>\<^sub>p &&
  \<lceil>((s_2 * q) <= ((t - 1) * q))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (starts + 1))\<rceil>\<^sub>p &&
  \<lceil>((starts + 1) < (s_2 * q))\<rceil>\<^sub>p &&
  \<lceil>(MusicLoopInvariant t s q (starts + 1) (s_2 * q))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (t::int) (s::int) (q::int) (s_2::int) (starts::int).
      ((s_2 < t) \<longrightarrow>
      (2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      (1 <= s_2) \<longrightarrow>
      (s_2 <= ((t - 1) * q)) \<longrightarrow>
      (0 <= starts) \<longrightarrow>
      (starts < s_2) \<longrightarrow>
      (MusicLoopInvariant t s q starts s_2) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MusicLoopInvariant t s q (starts + 1) (s_2 * q))\<rceil>\<^sub>p &&
  \<lceil>((s_2 * q) <= ((t - 1) * q))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (t::int) (s::int) (q::int) (s_2::int) (starts::int).
      ((s_2 < t) \<longrightarrow>
      (2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      (1 <= s_2) \<longrightarrow>
      (s_2 <= ((t - 1) * q)) \<longrightarrow>
      (0 <= starts) \<longrightarrow>
      (starts < s_2) \<longrightarrow>
      (MusicLoopInvariant t s q starts s_2) \<longrightarrow>
      (MusicLoopInvariant t s q (starts + 1) (s_2 * q))))"

abbreviation solver_entail_wit_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (t::int) (s::int) (q::int) (s_2::int) (starts::int).
      ((s_2 < t) \<longrightarrow>
      (2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      (1 <= s_2) \<longrightarrow>
      (s_2 <= ((t - 1) * q)) \<longrightarrow>
      (0 <= starts) \<longrightarrow>
      (starts < s_2) \<longrightarrow>
      (MusicLoopInvariant t s q starts s_2) \<longrightarrow>
      ((s_2 * q) <= ((t - 1) * q))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (t::int) (s::int) (q::int) (s_2::int) (starts::int).
      ((s_2 >= t) \<longrightarrow>
      (2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      (1 <= s_2) \<longrightarrow>
      (s_2 <= ((t - 1) * q)) \<longrightarrow>
      (0 <= starts) \<longrightarrow>
      (starts < s_2) \<longrightarrow>
      (MusicLoopInvariant t s q starts s_2) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec t s q starts)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (t::int) (s::int) (q::int) (s_2::int) (starts::int).
      ((s_2 >= t) \<longrightarrow>
      (2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      (1 <= s_2) \<longrightarrow>
      (s_2 <= ((t - 1) * q)) \<longrightarrow>
      (0 <= starts) \<longrightarrow>
      (starts < s_2) \<longrightarrow>
      (MusicLoopInvariant t s q starts s_2) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec t s q starts)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (t::int) (s::int) (q::int) (s_2::int) (starts::int).
      ((s_2 >= t) \<longrightarrow>
      (2 <= q) \<longrightarrow>
      (q <= 10000) \<longrightarrow>
      (1 <= s) \<longrightarrow>
      (s < t) \<longrightarrow>
      (t <= 100000) \<longrightarrow>
      (1 <= s_2) \<longrightarrow>
      (s_2 <= ((t - 1) * q)) \<longrightarrow>
      (0 <= starts) \<longrightarrow>
      (starts < s_2) \<longrightarrow>
      (MusicLoopInvariant t s q starts s_2) \<longrightarrow>
      (Spec t s q starts)))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec", "MusicLoopInvariant"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P045_569A_music_goal_Operations 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"

end
