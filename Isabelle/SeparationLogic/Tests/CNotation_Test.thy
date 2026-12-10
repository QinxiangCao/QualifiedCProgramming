theory CNotation_Test
  imports SimpleC_SL.CNotation
begin

text \<open>This deliberately degenerate model establishes satisfiability only.
  It is NOT a C ABI or a faithful executable address evaluator.\<close>

definition diagnostic_eval :: "rvalue_expr \<Rightarrow> int" where
  "diagnostic_eval _ = 1"

interpretation remaining_contract: c_notation_source_contract_Internal
  "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0"
  diagnostic_eval 4 "\<lambda>_ _. True" "\<lambda>_ _. True"
  by unfold_locales (auto simp: Proper_def respectful_def diagnostic_eval_def)

lemma source_sizes:
  "remaining_contract.sizeof_front_end_type FET_bool = 1 \<and>
   remaining_contract.sizeof_front_end_type FET_int = 4 \<and>
   remaining_contract.sizeof_front_end_type FET_int128 = 16 \<and>
   remaining_contract.sizeof_front_end_type FET_long_double = 16 \<and>
   remaining_contract.sizeof_front_end_type FET_ptr = 4"
  by (simp add: remaining_contract.sizeof_front_end_type_def
      c_size_parameters_Internal.sizeof_front_end_type_of_ptr_size.simps)

lemma rejected_field_injectivity:
  fixes ev :: "rvalue_expr \<Rightarrow> int"
  assumes ev: "ev = (\<lambda>_. 1)"
  shows "\<not> (\<forall>x y F. ev (RE_addr_of (LE_arrow_field x F)) =
    ev (RE_addr_of (LE_arrow_field y F)) \<longrightarrow> x = y)"
proof
  assume all: "\<forall>x y F. ev (RE_addr_of (LE_arrow_field x F)) =
    ev (RE_addr_of (LE_arrow_field y F)) \<longrightarrow> x = y"
  have "RE_const 0 FET_bool = RE_addr_of (LE_var [])"
    using all ev by blast
  then show False by simp
qed

lemma bool_expression_constructors_preserve_the_type:
  "RE_const p FET_bool = RE_const p FET_bool \<and>
   LE_array_subst (LE_var name) i = LE_array_subst (LE_var name) i"
  by simp

text \<open>The source TestNotations_Internal Goal using the excluded inverse axiom
  cannot in general be recovered from the remaining contract.  In this model
  take p = 0 and q = 1; equal observed field addresses do not imply q = p + size*10.
  This is a countermodel of the remaining contract, not a production evaluator.\<close>
lemma excluded_consumer_counterexample:
  "diagnostic_eval (RE_addr_of (LE_arrow_field (RE_const 1 (FET_alias name)) field)) =
   diagnostic_eval (RE_addr_of (LE_arrow_field (RE_add_pi (RE_const 0 (FET_alias name)) 10) field)) \<and>
   (1::int) \<noteq> 0 + remaining_contract.sizeof_front_end_type (FET_alias name) * 10"
  by (simp add: diagnostic_eval_def remaining_contract.sizeof_front_end_type_def
      c_size_parameters_Internal.sizeof_front_end_type_of_ptr_size.simps)

context c_notation_source_contract_Internal
begin

text \<open>Separate boundary check: the remaining source rules cannot be
  extended with unrestricted literal-address evaluation. This additional
  premise is NOT a source axiom and is NOT added to production.\<close>
lemma literal_address_evaluation_is_incompatible:
  assumes literal: "\<And>p t. eval_addr_expr (RE_const p t) = p"
  shows False
proof -
  have b: "eval_addr_expr (RE_const
      (eval_addr_expr (RE_addr_of (LE_var [])) + 1 * sizeof_front_end_type FET_bool) FET_bool) =
    eval_addr_expr (RE_addr_of (LE_array_subst (LE_var []) 1))"
    by (rule eval_addr_expr_congr[proper_rule], rule addr_of_array_subst)
  have i: "eval_addr_expr (RE_const
      (eval_addr_expr (RE_addr_of (LE_var [])) + 1 * sizeof_front_end_type FET_int) FET_int) =
    eval_addr_expr (RE_addr_of (LE_array_subst (LE_var []) 1))"
    by (rule eval_addr_expr_congr[proper_rule], rule addr_of_array_subst)
  show False using b i
    by (simp only: literal sizeof_bool sizeof_int mult_1; linarith)
qed

end

ML \<open>
  val thy = @{theory};
  val _ = if Thm.nprems_of @{thm c_layout_operations_Internal.sizeof_front_end_type_def} = 0 then ()
    else error "sizeof definition unexpectedly requires layout laws";
  val _ = if can (Global_Theory.get_thm thy)
      "CNotation.c_notation_source_contract_Internal.addr_of_arrow_field_inv"
    then error "Excluded inverse axiom reintroduced" else ();
  val space = Facts.space_of (Global_Theory.facts_of thy);
  fun owned ((name, _), _) = String.isPrefix "SimpleC_SL."
    (#theory_long_name (Name_Space.the_entry space name));
  val facts = filter owned (Global_Theory.all_thms_of thy false);
  val _ = if null facts then error "Empty SimpleC oracle scan" else ();
  val _ = if null (Thm_Deps.all_oracles (map #2 facts)) then ()
    else error "SimpleC foundation exported fact depends on an oracle";
\<close>

end
