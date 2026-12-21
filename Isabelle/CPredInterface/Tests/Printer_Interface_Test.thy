theory Printer_Interface_Test
  imports SimpleC_Printer_Interface.IsabellePrinterPrelude
begin

context includes qcp_sac
begin
unbundle qcp_sac
lemma pure_notation_without_spatial_instance:
  "(PURE b) = DerivedNamesSig.coq_prop b"
  "\<lceil>b\<rceil>\<^sub>p = DerivedNamesSig.coq_prop b"
  "(EX x. F x) = DerivedNamesSig.exp F"
  by (rule refl)+
end

locale InterfaceProgram = QCP32BE_Operations + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
context InterfaceProgram
begin
context includes qcp_c_notation and qcp_sac and qcp_typed_store
begin
lemma printer_variable_address_expansion:
  "&(''i'') = eval_addr_expr (RE_addr_of (LE_var ''i''))"
  by (rule refl)

definition printer_long_assertion :: "int \<Rightarrow> bool" where
  "printer_long_assertion x \<longleftrightarrow>
    (((variable_address ''i'') # INT |-> x) |-- (EX y::int.
      \<lceil>0\<le>y\<rceil>\<^sub>p && \<lceil>1\<le>y\<rceil>\<^sub>p && \<lceil>2\<le>y\<rceil>\<^sub>p &&
      \<lceil>3\<le>y\<rceil>\<^sub>p && \<lceil>4\<le>y\<rceil>\<^sub>p && \<lceil>5\<le>y\<rceil>\<^sub>p &&
      \<lceil>6\<le>y\<rceil>\<^sub>p && \<lceil>7\<le>y\<rceil>\<^sub>p && \<lceil>8\<le>y\<rceil>\<^sub>p &&
      \<lceil>9\<le>y\<rceil>\<^sub>p && \<lceil>10\<le>y\<rceil>\<^sub>p && \<lceil>11\<le>y\<rceil>\<^sub>p &&
      \<lceil>12\<le>y\<rceil>\<^sub>p && \<lceil>13\<le>y\<rceil>\<^sub>p &&
      ((variable_address ''a'') # INT |-> y) ** ((variable_address ''b'') # INT |-> y) ** ((variable_address ''c'') # INT |-> y) **
      ((variable_address ''d'') # INT |-> y) ** ((variable_address ''e'') # INT |-> y) ** ((variable_address ''i'') # INT |-> x)))"
end
context includes simplec_c_notation
begin
lemma legacy_field_address_expansion:
  "&((LE_arrow_field (RE_const p (FET_alias ''pair'')) ''a'')) =
    eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''pair'')) ''a''))"
  by (rule refl)
end
end

context
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
begin
interpretation proof_ops?: DerivedNamesSig join is_unit by unfold_locales
unbundle qcp_sac

lemma anonymous_proof_notation:
  "(P |-- Q) = DerivedNamesSig.derivable1 P Q"
  "(P --||-- Q) = DerivedNamesSig.logic_equiv P Q"
  "(TT && P) = DerivedNamesSig.andp DerivedNamesSig.truep P"
  "(P || Q) = DerivedNamesSig.orp P Q"
  "\<lceil>b\<rceil>\<^sub>p = DerivedNamesSig.coq_prop b"
  "sepcon P emp = DerivedNamesSig.sepcon join P (DerivedNamesSig.emp is_unit)"
  by (rule refl)+
end

lemma negative_shift_count:
  "qcp_shiftl (-9) (-1) = (-5)"
  "qcp_shiftr (-9) 1 = (-5)"
  "qcp_shiftr 3 (-2) = 12"
  by (simp_all add: qcp_shiftl_def qcp_shiftr_def)

lemma same_carrier_distinct_join:
  "DerivedNamesSig.sepcon (\<lambda>(_::bool) _ _. True) {False} {False} \<noteq>
    DerivedNamesSig.sepcon (\<lambda>(_::bool) _ _. False) {False} {False}"
  by (auto simp: DerivedNamesSig.sepcon_def)

lemma strategy_floor_signs:
  "qcp_strategy_div (-5) 3 = -2"
  "qcp_strategy_div 5 (-3) = -2"
  "qcp_strategy_div (-5) (-3) = 1"
  "qcp_strategy_div 7 0 = 0"
  "qcp_strategy_div (-5) 3 \<noteq> zquot (-5) 3"
  by (simp_all add: qcp_strategy_div_def zquot_def signed_divide_int_def)

lemma arbitrary_list_default:
  "Znth (-1) (xs::'a list) d = Znth 0 xs d"
  "Znth 0 ([]::'a list) d = d"
  by (simp_all add: Znth_def)

context QCP_Operations_Internal
begin
unbundle qcp_sac
unbundle qcp_typed_store

lemma notation_roundtrip:
  "(P ** Q) = sepcon P Q"
  "(P -* Q) = wand P Q"
  "(PURE p) = coq_prop p"
  "\<lceil>p\<rceil>\<^sub>p = coq_prop p"
  "(EX x. F x) = exp F"
  "(ALL x. F x) = allp F"
  "(P |-- Q) = derivable1 P Q"
  "(P && Q) = andp P Q"
  "(P || Q) = orp P Q"
  "(a # INT |-> v) = store_int a v"
  "(a # PTR |->_) = undef_store_ptr a"
  by (rule refl)+

lemma typed_universal_group:
  "(\<forall>(x::int) (xs::int list) (y::bool). P x xs y) =
    (\<forall>x::int. \<forall>xs::int list. \<forall>y::bool. P x xs y)"
  by (rule refl)

term "IntArray.full p n xs"
term "IntArray2.full p n m xs"
term "IntArray3.full p n m k xs"
term "IntPtrArray2.full p n xs"
end

context QCP32BE_Operations
begin
unbundle qcp_sac
unbundle qcp_sac
term "(PURE (x < (y::int))) ** emp"
term "EX (x::int). IntArray.full p n xs"
end

context QCP32LE_Operations
begin
unbundle qcp_sac
term "(PURE (x < (y::int))) ** emp"
end

context QCP64BE_Operations
begin
unbundle qcp_sac
term "(PURE (x < (y::int))) ** emp"
end

context QCP64LE_Operations
begin
unbundle qcp_sac
term "(PURE (x < (y::int))) ** emp"
end

lemma nested_default_type_inference:
  "(\<forall>(rows::int list list) default_row.
      Zlength (Znth 0 rows default_row) = 2 \<longrightarrow>
      Znth 0 (Znth 0 rows default_row) 0 = 0) =
    (\<forall>(rows::int list list) (default_row::int list).
      Zlength (Znth 0 rows default_row) = 2 \<longrightarrow>
      Znth 0 (Znth 0 rows default_row) 0 = 0)"
  by (rule refl)

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
unbundle qcp_sac
lemma anonymous_profile_spatial_notation:
  "P ** Q = DerivedNamesSig.sepcon FunAssertion.SL.join P Q"
  "P -* Q = DerivedNamesSig.wand FunAssertion.SL.join P Q"
  "emp = DerivedNamesSig.emp FunAssertion.SL.is_unit"
  by (rule refl)+
end

ML \<open>
  val _ = if can (Syntax.read_prop @{context}) "(P ** Q) = P" then
    error "Printer notation escaped its operation context" else ();
  val _ = List.app (fn th =>
    if Thm.nprems_of th = 0 andalso null (Thm_Deps.all_oracles [th]) then ()
    else error "Printer integer definition has a premise or oracle")
    [@{thm qcp_shiftl_def}, @{thm qcp_shiftr_def}, @{thm qcp_strategy_div_def}];
\<close>

end
