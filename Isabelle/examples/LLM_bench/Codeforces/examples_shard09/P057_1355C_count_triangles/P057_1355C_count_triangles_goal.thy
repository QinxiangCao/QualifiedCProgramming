theory P057_1355C_count_triangles_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P057_1355C_count_triangles_lib"
begin

named_theorems P057_1355C_count_triangles_goal_vc_proofs "Primary VC proofs"

locale P057_1355C_count_triangles_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int).
      ((1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''total''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int).
      ((1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''s''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') 0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)) |-- (  \<lceil>((A + B) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (A + B))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((B + C) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (B + C))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''xlo''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((s - C) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (s - C))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((A <= (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''xlo''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((s - C) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (s - C))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((A > (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''xhi''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((s - B) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (s - B))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B >= (s - B)) \<longrightarrow>
      (A > (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''xhi''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((s - B) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (s - B))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((A <= (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''xhi''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') (s - C))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((s - B) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (s - B))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B >= (s - B)) \<longrightarrow>
      (A <= (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''xhi''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') (s - C))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((s - B) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (s - B))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo > xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''pairs''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>(((xhi - xlo) + 1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((xhi - xlo) + 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''pairs''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>(((xhi - xlo) + 1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((xhi - xlo) + 1))\<rceil>\<^sub>p)))))"

abbreviation solver_safety_wit_11_split_goal_1 :: "bool" where
  "solver_safety_wit_11_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''pairs''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>(((xhi - xlo) + 1) <= 9223372036854775807)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11_split_goal_2 :: "bool" where
  "solver_safety_wit_11_split_goal_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''pairs''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>((-9223372036854775808) <= ((xhi - xlo) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''pairs''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>((xhi - xlo) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (xhi - xlo))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''pairs''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>((xhi - xlo) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (xhi - xlo))\<rceil>\<^sub>p)))))"

abbreviation solver_safety_wit_12_split_goal_1 :: "bool" where
  "solver_safety_wit_12_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''pairs''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>((xhi - xlo) <= 9223372036854775807)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12_split_goal_2 :: "bool" where
  "solver_safety_wit_12_split_goal_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''pairs''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>((-9223372036854775808) <= (xhi - xlo))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''pairs''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''zhi''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') ((xhi - xlo) + 1))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>((s - 1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (s - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''zhi''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') ((xhi - xlo) + 1))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((D >= (s - 1)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''zhi''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') ((xhi - xlo) + 1))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>((s - 1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (s - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((D >= (s - 1)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''zhi''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') ((xhi - xlo) + 1))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') pairs)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''zhi'') zhi)) |-- (  \<lceil>((total + (pairs * ((zhi - C) + 1))) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (total + (pairs * ((zhi - C) + 1))))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') pairs)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''zhi'') zhi)) |-- (  \<lceil>((total + (pairs * ((zhi - C) + 1))) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (total + (pairs * ((zhi - C) + 1))))\<rceil>\<^sub>p)))))"

abbreviation solver_safety_wit_18_split_goal_1 :: "bool" where
  "solver_safety_wit_18_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') pairs)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''zhi'') zhi)) |-- (  \<lceil>((total + (pairs * ((zhi - C) + 1))) <= 9223372036854775807)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18_split_goal_2 :: "bool" where
  "solver_safety_wit_18_split_goal_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') pairs)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''zhi'') zhi)) |-- (  \<lceil>((-9223372036854775808) <= (total + (pairs * ((zhi - C) + 1))))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_19 :: "bool" where
  "solver_safety_wit_19 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') pairs)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''zhi'') zhi)) |-- (  \<lceil>((pairs * ((zhi - C) + 1)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (pairs * ((zhi - C) + 1)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') pairs)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''zhi'') zhi)) |-- (  \<lceil>((pairs * ((zhi - C) + 1)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (pairs * ((zhi - C) + 1)))\<rceil>\<^sub>p)))))"

abbreviation solver_safety_wit_19_split_goal_1 :: "bool" where
  "solver_safety_wit_19_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') pairs)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''zhi'') zhi)) |-- (  \<lceil>((pairs * ((zhi - C) + 1)) <= 9223372036854775807)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_19_split_goal_2 :: "bool" where
  "solver_safety_wit_19_split_goal_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') pairs)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''zhi'') zhi)) |-- (  \<lceil>((-9223372036854775808) <= (pairs * ((zhi - C) + 1)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_20 :: "bool" where
  "solver_safety_wit_20 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') pairs)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''zhi'') zhi)) |-- (  \<lceil>(((zhi - C) + 1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((zhi - C) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_21 :: "bool" where
  "solver_safety_wit_21 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') pairs)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''zhi'') zhi)) |-- (  \<lceil>((zhi - C) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (zhi - C))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_22 :: "bool" where
  "solver_safety_wit_22 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xlo'') xlo)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''xhi'') xhi)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''pairs'') pairs)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''zhi'') zhi)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_23 :: "bool" where
  "solver_safety_wit_23 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') (total + (pairs * ((zhi - C) + 1))))) |-- (  \<lceil>((s + 1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (s + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_24 :: "bool" where
  "solver_safety_wit_24 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') (total + (pairs * ((zhi - C) + 1))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_25 :: "bool" where
  "solver_safety_wit_25 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi < C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((s + 1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (s + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_26 :: "bool" where
  "solver_safety_wit_26 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi < C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''A'') A)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''B'') B)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''C'') C)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''D'') D)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''s'') s)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int).
      ((1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= A)\<rceil>\<^sub>p &&
  \<lceil>(A <= B)\<rceil>\<^sub>p &&
  \<lceil>(B <= C)\<rceil>\<^sub>p &&
  \<lceil>(C <= D)\<rceil>\<^sub>p &&
  \<lceil>(D <= 500000)\<rceil>\<^sub>p &&
  \<lceil>((A + B) <= (A + B))\<rceil>\<^sub>p &&
  \<lceil>((A + B) <= ((B + C) + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((A + B) - (A + B)) * 250000000000))\<rceil>\<^sub>p &&
  \<lceil>(TrianglePrefix A B C D (A + B) (0::int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int).
      ((1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(TrianglePrefix A B C D (A + B) (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int).
      ((1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      (TrianglePrefix A B C D (A + B) (0::int))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B < (s - B)) \<longrightarrow>
      (A > (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= A)\<rceil>\<^sub>p &&
  \<lceil>(A <= B)\<rceil>\<^sub>p &&
  \<lceil>(B <= C)\<rceil>\<^sub>p &&
  \<lceil>(C <= D)\<rceil>\<^sub>p &&
  \<lceil>(D <= 500000)\<rceil>\<^sub>p &&
  \<lceil>((A + B) <= s)\<rceil>\<^sub>p &&
  \<lceil>(s <= (B + C))\<rceil>\<^sub>p &&
  \<lceil>(0 <= total)\<rceil>\<^sub>p &&
  \<lceil>(total <= ((s - (A + B)) * 250000000000))\<rceil>\<^sub>p &&
  \<lceil>(A = (max A (s - C) :: int))\<rceil>\<^sub>p &&
  \<lceil>(B = (min B (s - B) :: int))\<rceil>\<^sub>p &&
  \<lceil>(A <= B)\<rceil>\<^sub>p &&
  \<lceil>(TrianglePrefix A B C D s total)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B < (s - B)) \<longrightarrow>
      (A > (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(B = (min B (s - B) :: int))\<rceil>\<^sub>p &&
  \<lceil>(A = (max A (s - C) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B < (s - B)) \<longrightarrow>
      (A > (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      (B = (min B (s - B) :: int))))"

abbreviation solver_entail_wit_2_1_split_goal_2 :: "bool" where
  "solver_entail_wit_2_1_split_goal_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B < (s - B)) \<longrightarrow>
      (A > (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      (A = (max A (s - C) :: int))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B >= (s - B)) \<longrightarrow>
      (A > (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= A)\<rceil>\<^sub>p &&
  \<lceil>(A <= B)\<rceil>\<^sub>p &&
  \<lceil>(B <= C)\<rceil>\<^sub>p &&
  \<lceil>(C <= D)\<rceil>\<^sub>p &&
  \<lceil>(D <= 500000)\<rceil>\<^sub>p &&
  \<lceil>((A + B) <= s)\<rceil>\<^sub>p &&
  \<lceil>(s <= (B + C))\<rceil>\<^sub>p &&
  \<lceil>(0 <= total)\<rceil>\<^sub>p &&
  \<lceil>(total <= ((s - (A + B)) * 250000000000))\<rceil>\<^sub>p &&
  \<lceil>(A = (max A (s - C) :: int))\<rceil>\<^sub>p &&
  \<lceil>((s - B) = (min B (s - B) :: int))\<rceil>\<^sub>p &&
  \<lceil>(A <= (s - B))\<rceil>\<^sub>p &&
  \<lceil>(TrianglePrefix A B C D s total)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B >= (s - B)) \<longrightarrow>
      (A > (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((s - B) = (min B (s - B) :: int))\<rceil>\<^sub>p &&
  \<lceil>(A = (max A (s - C) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B >= (s - B)) \<longrightarrow>
      (A > (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((s - B) = (min B (s - B) :: int))))"

abbreviation solver_entail_wit_2_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_2_split_goal_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B >= (s - B)) \<longrightarrow>
      (A > (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      (A = (max A (s - C) :: int))))"

abbreviation solver_entail_wit_2_3 :: "bool" where
  "solver_entail_wit_2_3 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B < (s - B)) \<longrightarrow>
      (A <= (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= A)\<rceil>\<^sub>p &&
  \<lceil>(A <= B)\<rceil>\<^sub>p &&
  \<lceil>(B <= C)\<rceil>\<^sub>p &&
  \<lceil>(C <= D)\<rceil>\<^sub>p &&
  \<lceil>(D <= 500000)\<rceil>\<^sub>p &&
  \<lceil>((A + B) <= s)\<rceil>\<^sub>p &&
  \<lceil>(s <= (B + C))\<rceil>\<^sub>p &&
  \<lceil>(0 <= total)\<rceil>\<^sub>p &&
  \<lceil>(total <= ((s - (A + B)) * 250000000000))\<rceil>\<^sub>p &&
  \<lceil>((s - C) = (max A (s - C) :: int))\<rceil>\<^sub>p &&
  \<lceil>(B = (min B (s - B) :: int))\<rceil>\<^sub>p &&
  \<lceil>((s - C) <= B)\<rceil>\<^sub>p &&
  \<lceil>(TrianglePrefix A B C D s total)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B < (s - B)) \<longrightarrow>
      (A <= (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(B = (min B (s - B) :: int))\<rceil>\<^sub>p &&
  \<lceil>((s - C) = (max A (s - C) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_3_split_goal_1 :: "bool" where
  "solver_entail_wit_2_3_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B < (s - B)) \<longrightarrow>
      (A <= (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      (B = (min B (s - B) :: int))))"

abbreviation solver_entail_wit_2_3_split_goal_2 :: "bool" where
  "solver_entail_wit_2_3_split_goal_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B < (s - B)) \<longrightarrow>
      (A <= (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((s - C) = (max A (s - C) :: int))))"

abbreviation solver_entail_wit_2_4 :: "bool" where
  "solver_entail_wit_2_4 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B >= (s - B)) \<longrightarrow>
      (A <= (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= A)\<rceil>\<^sub>p &&
  \<lceil>(A <= B)\<rceil>\<^sub>p &&
  \<lceil>(B <= C)\<rceil>\<^sub>p &&
  \<lceil>(C <= D)\<rceil>\<^sub>p &&
  \<lceil>(D <= 500000)\<rceil>\<^sub>p &&
  \<lceil>((A + B) <= s)\<rceil>\<^sub>p &&
  \<lceil>(s <= (B + C))\<rceil>\<^sub>p &&
  \<lceil>(0 <= total)\<rceil>\<^sub>p &&
  \<lceil>(total <= ((s - (A + B)) * 250000000000))\<rceil>\<^sub>p &&
  \<lceil>((s - C) = (max A (s - C) :: int))\<rceil>\<^sub>p &&
  \<lceil>((s - B) = (min B (s - B) :: int))\<rceil>\<^sub>p &&
  \<lceil>((s - C) <= (s - B))\<rceil>\<^sub>p &&
  \<lceil>(TrianglePrefix A B C D s total)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B >= (s - B)) \<longrightarrow>
      (A <= (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((s - B) = (min B (s - B) :: int))\<rceil>\<^sub>p &&
  \<lceil>((s - C) = (max A (s - C) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_4_split_goal_1 :: "bool" where
  "solver_entail_wit_2_4_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B >= (s - B)) \<longrightarrow>
      (A <= (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((s - B) = (min B (s - B) :: int))))"

abbreviation solver_entail_wit_2_4_split_goal_2 :: "bool" where
  "solver_entail_wit_2_4_split_goal_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((B >= (s - B)) \<longrightarrow>
      (A <= (s - C)) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((s - C) = (max A (s - C) :: int))))"

abbreviation solver_entail_wit_3_1 :: "bool" where
  "solver_entail_wit_3_1 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((D < (s - 1)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= A)\<rceil>\<^sub>p &&
  \<lceil>(A <= B)\<rceil>\<^sub>p &&
  \<lceil>(B <= C)\<rceil>\<^sub>p &&
  \<lceil>(C <= D)\<rceil>\<^sub>p &&
  \<lceil>(D <= 500000)\<rceil>\<^sub>p &&
  \<lceil>((A + B) <= s)\<rceil>\<^sub>p &&
  \<lceil>(s <= (B + C))\<rceil>\<^sub>p &&
  \<lceil>(0 <= total)\<rceil>\<^sub>p &&
  \<lceil>(total <= ((s - (A + B)) * 250000000000))\<rceil>\<^sub>p &&
  \<lceil>(xlo = (max A (s - C) :: int))\<rceil>\<^sub>p &&
  \<lceil>(xhi = (min B (s - B) :: int))\<rceil>\<^sub>p &&
  \<lceil>(xlo <= xhi)\<rceil>\<^sub>p &&
  \<lceil>(((xhi - xlo) + 1) = ((xhi - xlo) + 1))\<rceil>\<^sub>p &&
  \<lceil>(1 <= ((xhi - xlo) + 1))\<rceil>\<^sub>p &&
  \<lceil>(((xhi - xlo) + 1) <= 500000)\<rceil>\<^sub>p &&
  \<lceil>(D = (min D (s - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(TrianglePrefix A B C D s total)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((D < (s - 1)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(D = (min D (s - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(((xhi - xlo) + 1) <= 500000)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_1_split_goal_1 :: "bool" where
  "solver_entail_wit_3_1_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((D < (s - 1)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      (D = (min D (s - 1) :: int))))"

abbreviation solver_entail_wit_3_1_split_goal_2 :: "bool" where
  "solver_entail_wit_3_1_split_goal_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((D < (s - 1)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      (((xhi - xlo) + 1) <= 500000)))"

abbreviation solver_entail_wit_3_2 :: "bool" where
  "solver_entail_wit_3_2 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((D >= (s - 1)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= A)\<rceil>\<^sub>p &&
  \<lceil>(A <= B)\<rceil>\<^sub>p &&
  \<lceil>(B <= C)\<rceil>\<^sub>p &&
  \<lceil>(C <= D)\<rceil>\<^sub>p &&
  \<lceil>(D <= 500000)\<rceil>\<^sub>p &&
  \<lceil>((A + B) <= s)\<rceil>\<^sub>p &&
  \<lceil>(s <= (B + C))\<rceil>\<^sub>p &&
  \<lceil>(0 <= total)\<rceil>\<^sub>p &&
  \<lceil>(total <= ((s - (A + B)) * 250000000000))\<rceil>\<^sub>p &&
  \<lceil>(xlo = (max A (s - C) :: int))\<rceil>\<^sub>p &&
  \<lceil>(xhi = (min B (s - B) :: int))\<rceil>\<^sub>p &&
  \<lceil>(xlo <= xhi)\<rceil>\<^sub>p &&
  \<lceil>(((xhi - xlo) + 1) = ((xhi - xlo) + 1))\<rceil>\<^sub>p &&
  \<lceil>(1 <= ((xhi - xlo) + 1))\<rceil>\<^sub>p &&
  \<lceil>(((xhi - xlo) + 1) <= 500000)\<rceil>\<^sub>p &&
  \<lceil>((s - 1) = (min D (s - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(TrianglePrefix A B C D s total)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((D >= (s - 1)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((s - 1) = (min D (s - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(((xhi - xlo) + 1) <= 500000)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_2_split_goal_1 :: "bool" where
  "solver_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((D >= (s - 1)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((s - 1) = (min D (s - 1) :: int))))"

abbreviation solver_entail_wit_3_2_split_goal_2 :: "bool" where
  "solver_entail_wit_3_2_split_goal_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int).
      ((D >= (s - 1)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      (((xhi - xlo) + 1) <= 500000)))"

abbreviation solver_entail_wit_4_1 :: "bool" where
  "solver_entail_wit_4_1 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= A)\<rceil>\<^sub>p &&
  \<lceil>(A <= B)\<rceil>\<^sub>p &&
  \<lceil>(B <= C)\<rceil>\<^sub>p &&
  \<lceil>(C <= D)\<rceil>\<^sub>p &&
  \<lceil>(D <= 500000)\<rceil>\<^sub>p &&
  \<lceil>((A + B) <= (s + 1))\<rceil>\<^sub>p &&
  \<lceil>((s + 1) <= ((B + C) + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (total + (pairs * ((zhi - C) + 1))))\<rceil>\<^sub>p &&
  \<lceil>((total + (pairs * ((zhi - C) + 1))) <= (((s + 1) - (A + B)) * 250000000000))\<rceil>\<^sub>p &&
  \<lceil>(TrianglePrefix A B C D (s + 1) (total + (pairs * ((zhi - C) + 1))))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(TrianglePrefix A B C D (s + 1) (total + (((xhi - xlo) + 1) * ((zhi - C) + 1))))\<rceil>\<^sub>p &&
  \<lceil>((total + (((xhi - xlo) + 1) * ((zhi - C) + 1))) <= (((s + 1) - (A + B)) * 250000000000))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (total + (((xhi - xlo) + 1) * ((zhi - C) + 1))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_1_split_goal_1 :: "bool" where
  "solver_entail_wit_4_1_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      (TrianglePrefix A B C D (s + 1) (total + (((xhi - xlo) + 1) * ((zhi - C) + 1))))))"

abbreviation solver_entail_wit_4_1_split_goal_2 :: "bool" where
  "solver_entail_wit_4_1_split_goal_2 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((total + (((xhi - xlo) + 1) * ((zhi - C) + 1))) <= (((s + 1) - (A + B)) * 250000000000))))"

abbreviation solver_entail_wit_4_1_split_goal_3 :: "bool" where
  "solver_entail_wit_4_1_split_goal_3 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi >= C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      (0 <= (total + (((xhi - xlo) + 1) * ((zhi - C) + 1))))))"

abbreviation solver_entail_wit_4_2 :: "bool" where
  "solver_entail_wit_4_2 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi < C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= A)\<rceil>\<^sub>p &&
  \<lceil>(A <= B)\<rceil>\<^sub>p &&
  \<lceil>(B <= C)\<rceil>\<^sub>p &&
  \<lceil>(C <= D)\<rceil>\<^sub>p &&
  \<lceil>(D <= 500000)\<rceil>\<^sub>p &&
  \<lceil>((A + B) <= (s + 1))\<rceil>\<^sub>p &&
  \<lceil>((s + 1) <= ((B + C) + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= total)\<rceil>\<^sub>p &&
  \<lceil>(total <= (((s + 1) - (A + B)) * 250000000000))\<rceil>\<^sub>p &&
  \<lceil>(TrianglePrefix A B C D (s + 1) total)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi < C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(TrianglePrefix A B C D (s + 1) total)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_2_split_goal_1 :: "bool" where
  "solver_entail_wit_4_2_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int) (xlo::int) (xhi::int) (pairs::int) (zhi::int).
      ((zhi < C) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= (B + C)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (xlo = (max A (s - C) :: int)) \<longrightarrow>
      (xhi = (min B (s - B) :: int)) \<longrightarrow>
      (xlo <= xhi) \<longrightarrow>
      (pairs = ((xhi - xlo) + 1)) \<longrightarrow>
      (1 <= pairs) \<longrightarrow>
      (pairs <= 500000) \<longrightarrow>
      (zhi = (min D (s - 1) :: int)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      (TrianglePrefix A B C D (s + 1) total)))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((s > (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec A B C D total)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((s > (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec A B C D total)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (A::int) (B::int) (C::int) (D::int) (s::int) (total::int).
      ((s > (B + C)) \<longrightarrow>
      (1 <= A) \<longrightarrow>
      (A <= B) \<longrightarrow>
      (B <= C) \<longrightarrow>
      (C <= D) \<longrightarrow>
      (D <= 500000) \<longrightarrow>
      ((A + B) <= s) \<longrightarrow>
      (s <= ((B + C) + 1)) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= ((s - (A + B)) * 250000000000)) \<longrightarrow>
      (TrianglePrefix A B C D s total) \<longrightarrow>
      (Spec A B C D total)))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec", "min", "max", "TrianglePrefix"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P057_1355C_count_triangles_goal_Operations 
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
  and proof_of_solver_safety_wit_12: "solver_safety_wit_12"
  and proof_of_solver_safety_wit_13: "solver_safety_wit_13"
  and proof_of_solver_safety_wit_14: "solver_safety_wit_14"
  and proof_of_solver_safety_wit_15: "solver_safety_wit_15"
  and proof_of_solver_safety_wit_16: "solver_safety_wit_16"
  and proof_of_solver_safety_wit_17: "solver_safety_wit_17"
  and proof_of_solver_safety_wit_18: "solver_safety_wit_18"
  and proof_of_solver_safety_wit_19: "solver_safety_wit_19"
  and proof_of_solver_safety_wit_20: "solver_safety_wit_20"
  and proof_of_solver_safety_wit_21: "solver_safety_wit_21"
  and proof_of_solver_safety_wit_22: "solver_safety_wit_22"
  and proof_of_solver_safety_wit_23: "solver_safety_wit_23"
  and proof_of_solver_safety_wit_24: "solver_safety_wit_24"
  and proof_of_solver_safety_wit_25: "solver_safety_wit_25"
  and proof_of_solver_safety_wit_26: "solver_safety_wit_26"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_entail_wit_2_3: "solver_entail_wit_2_3"
  and proof_of_solver_entail_wit_2_4: "solver_entail_wit_2_4"
  and proof_of_solver_entail_wit_3_1: "solver_entail_wit_3_1"
  and proof_of_solver_entail_wit_3_2: "solver_entail_wit_3_2"
  and proof_of_solver_entail_wit_4_1: "solver_entail_wit_4_1"
  and proof_of_solver_entail_wit_4_2: "solver_entail_wit_4_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"

end
