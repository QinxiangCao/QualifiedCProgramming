theory Printer_Poly_Witness_Test imports Printer_Poly_Witness_Check begin
ML_file "../tools/witness_audit.ML"
context begin
interpretation v: Poly_Operations by unfold_locales
unbundle qcp_sac
ML_val \<open>
val ctxt = @{context};
val thy = Proof_Context.theory_of ctxt;
val defs = map (Proof_Context.get_thm ctxt) [];
val ss = put_simpset HOL_basic_ss ctxt addsimps defs;
fun arity name = length (#1 (strip_type (Term.fastype_of (Syntax.read_term ctxt ("v." ^ name)))));
val _ = if arity "two_types" = 2 andalso arity "type_independent" = 1 then () else error "Unapplied TYPE signature lost";
val partial = Syntax.read_term ctxt "(v.two_types TYPE(int) :: bool itself => bool)";
val _ = if Term.fastype_of partial = @{typ "bool itself => bool"} then () else error "Partial application type changed";
fun body th = Thm.term_of (Thm.rhs_of (Simplifier.rewrite ss (Thm.cprop_of th)));
fun get n = Proof_Context.get_thm ctxt ("Printer_Poly_Witness_Proof." ^ n);
fun target text = Syntax.read_prop ctxt text |> Thm.cterm_of ctxt |> Goal.init;
fun resolves th goal = (case Seq.pull (resolve_tac ctxt [th] 1 goal) of
  SOME (st, _) => Thm.no_prems st | NONE => false);
val pair_goal = target "v.two_types TYPE('a) TYPE('b)";
val default_goal = target "v.default_value TYPE('a)";
val pair_signature = "'a itself => 'b itself => bool";
val _ = QCP_Witness_Audit.check ctxt "v.two_types" ["'a", "'b"] pair_signature (get "proof_of_two_types");
fun rejects name witness parameters typ =
  (case Exn.capture (fn () => QCP_Witness_Audit.check ctxt witness parameters typ (get name)) () of
    Exn.Exn (ERROR message) => if String.isPrefix "Witness proof is specialized" message then () else error message
  | Exn.Exn exn => Exn.reraise exn
  | Exn.Res _ => error "Production checker accepted an invalid generic proof");
val _ = rejects "concrete" "v.two_types" ["'a", "'b"] pair_signature;
val _ = rejects "merged" "v.two_types" ["'a", "'b"] pair_signature;
val _ = rejects "extra_sort" "v.default_value" ["'a"] "'a itself => bool";
val _ = QCP_Witness_Audit.check ctxt "v.type_independent" ["'a"] "'a itself => bool" (get "proof_of_type_independent");
val _ = if resolves (get "proof_of_two_types") pair_goal then () else error "Generic positive control failed";
val _ = if resolves (get "concrete") pair_goal then error "Concrete theorem accepted as generic" else ();
val _ = if resolves (get "merged") pair_goal then error "Merged types accepted as independent" else ();
val _ = if resolves (get "extra_sort") default_goal then error "Extra sort accepted" else ();
val generic = body (get "proof_of_two_types");
val _ = if length (Term.add_tvars generic []) = 2 then () else error "Independent type variable lost";
val _ = if null (Thm.prems_of (get "proof_of_two_types")) then () else error "Unexpected premise";
val _ = if exists (fn (_,sort) => member (op =) sort "Orderings.linorder") (Term.add_tvars (body (get "proof_of_ordered")) []) then () else error "Class constraint lost";
fun fact n = let val th = get ("proof_of_" ^ n)
  val _ = if null (Thm_Deps.all_oracles [th]) then () else error "Oracle dependency"
  val _ = if null (Thm.prems_of th) then () else error "Unexpected witness premise"
  in XML.Elem (("fact",[("name",n)]),[XML.Text (YXML.string_of_body (Term_XML.Encode.term_raw (body th)))]) end;
val phantom = get "proof_of_type_independent";
val _ = writeln ("PHANTOM_RAW_TVARS=" ^ string_of_int (length (Term.add_tvars (Thm.prop_of phantom) [])));
val _ = writeln "POLY_NEGATIVES_PASSED: concrete, merged, extra_sort";
\<close>
end
end
