theory Printer_Notation_Test
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition example_predicate :: "(rvalue_expr \<Rightarrow> addr) \<Rightarrow> addr \<Rightarrow> bool" where
  "example_predicate evaluate p \<longleftrightarrow> evaluate (RE_addr_of (LE_var ''p'')) = p"

context QCP32BE_Operations
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation
unbundle qcp_integer_notation

lemma program_address:
  "&(''p'') = eval_addr_expr (RE_addr_of (LE_var ''p''))" by (rule refl)
lemma field_address:
  "&(p # ''pair'' ->ₛ ''a'') = eval_addr_expr (RE_addr_of
    (LE_arrow_field (RE_const p (FET_alias ''pair'')) ''a''))" by (rule refl)
lemma nested_field_address:
  "&(p # ''outer'' ->ₛ ''a'' .ₛ ''b'' .ₛ ''c'') = eval_addr_expr (RE_addr_of
    (LE_dot_field (LE_dot_field (LE_arrow_field (RE_const p (FET_alias ''outer'')) ''a'') ''b'') ''c''))"
  by (rule refl)
lemma variable_field_address:
  "&(&(''p'') ->ₛ ''a'') = eval_addr_expr (RE_addr_of
    (LE_arrow_field (RE_addr_of (LE_var ''p'')) ''a''))" by (rule refl)
lemma offset_field_address:
  "&((p + i * sizeof(INT)) # ''pair'' ->ₛ ''a'') = eval_addr_expr (RE_addr_of
    (LE_arrow_field (RE_const (p + i * sizeof_front_end_type FET_int) (FET_alias ''pair'')) ''a''))"
  by (rule refl)
lemma calculated_field_address:
  "&(&(p # ''outer'' ->ₛ ''a'') # ''inner'' ->ₛ ''b'') = eval_addr_expr (RE_addr_of
    (LE_arrow_field (RE_const (eval_addr_expr (RE_addr_of
      (LE_arrow_field (RE_const p (FET_alias ''outer'')) ''a''))) (FET_alias ''inner'')) ''b''))"
  by (rule refl)
lemma field_store:
  "(&(p # ''pair'' ->ₛ ''a'') # INT |-> v) = store_int
    (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''pair'')) ''a''))) v"
  by (rule refl)
lemma type_size: "sizeof(INT) = sizeof_front_end_type FET_int" by (rule refl)
lemma alias_size: "sizeof(''alias'') = sizeof_front_end_type (FET_alias ''alias'')" by (rule refl)
lemma truncating_division: "(a \<div> b) = zquot a b" by (rule refl)
lemma truncating_remainder: "(a % b) = zrem a b" by (rule refl)
lemma negative_division: "((-3::int) \<div> 2) = -1" by (simp add: Coqlib.zquot_def)
lemma floor_is_different: "qcp_strategy_div (-3) 2 = -2" by (simp add: qcp_strategy_div_def)
lemma list_operators: "((#) x ((@) xs [])) = Cons x (append xs [])" by (rule refl)
lemma grouped_binders: "\<forall>a b::int. \<forall>xs ys::int list. a = a \<and> b = b \<and> xs = xs \<and> ys = ys"
  by simp
lemma bit_operations: "(a AND b, a OR b, a XOR b, NOT a) =
  (qcp_land a b, qcp_lor a b, qcp_lxor a b, qcp_lnot a)" by (rule refl)

local_setup \<open>Printer_External_Syntax.bind
  [("example_predicate", "Printer_Notation_Test.example_predicate eval_addr_expr")]\<close>
lemma bound_external:
  "example_predicate p = Printer_Notation_Test.example_predicate eval_addr_expr p" by (rule refl)
ML_val \<open>
  val _ = Printer_External_Syntax.check @{context}
    ["INT_MIN", "INT_MAX", "store_int", "Printer_Notation_Test.example_predicate eval_addr_expr"];
  val _ = if can (Printer_External_Syntax.bind [("unbound", "missing_external")]) @{context}
    then error "An unfixed external term was accepted" else ();
\<close>
end

definition first_value :: int where "first_value = 7"
definition second_value :: int where "second_value = 8"

context
  fixes evaluate :: "rvalue_expr \<Rightarrow> addr"
begin
ML_val \<open>
  val _ = Printer_External_Syntax.check @{context}
    ["evaluate", "example_predicate evaluate"];
\<close>
end

ML_val \<open>
  val _ = Printer_External_Syntax.check @{context} [];
  fun reject text =
    (case Exn.capture (Printer_External_Syntax.check @{context}) [text] of
      Exn.Exn (ERROR message) =>
        if String.isPrefix "Unbound external symbol: " message then () else error message
    | _ => error ("An undeclared external term was accepted: " ^ text));
  val _ = List.app reject
    ["missing_external", "id missing_external", "example_predicate missing_external", "evaluate"];
\<close>

context
begin
local_setup \<open>Printer_External_Syntax.bind
  [("first_value", "Printer_Notation_Test.second_value"), ("saved_value", "first_value")]\<close>
lemma selected_value: "first_value = Printer_Notation_Test.second_value" by (rule refl)
lemma target_scope: "saved_value = Printer_Notation_Test.first_value" by (rule refl)
end

ML_val \<open>
  val _ = if can (Syntax.read_term @{context}) "&(p # ''pair'' ->ₛ ''a'')"
    then error "Field notation escaped its bundle" else ();
\<close>
end
