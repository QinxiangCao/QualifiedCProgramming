(* Typed witness checks shared by generated-package audits and functional tests. *)
structure QCP_Witness_Audit =
struct
fun proposition ctxt name parameters type_signature =
  let
    val thy = Proof_Context.theory_of ctxt;
    val schema = Syntax.read_term ctxt ("(" ^ name ^ " :: " ^ type_signature ^ ")");
    val unknown = filter_out (Variable.is_fixed ctxt o fst) (Term.add_frees schema []);
    val _ = if null unknown then () else error "Unresolved witness name";
    val (arguments, result) = strip_type (fastype_of schema);
    fun parameter (Type ("itself", [TFree (n, sort)])) = (n, sort)
      | parameter _ = error "Witness has a non-TYPE parameter";
    val actual = map parameter arguments;
    val _ = if result = HOLogic.boolT andalso map #1 actual = parameters
      andalso length (distinct (op =) (map #1 actual)) = length parameters
      then () else error "Witness TYPE signature differs from manifest";
    val arguments = map (fn (n, sort) => Logic.mk_type (TFree (n, sort))) actual;
    val expected = HOLogic.mk_Trueprop (Envir.beta_eta_contract (list_comb (schema, arguments)));
    val expected = Variable.export_terms ctxt (Proof_Context.init_global thy) [expected] |> the_single;
  in Logic.unvarify_global expected end;

fun check ctxt name parameters type_signature th =
  let val thy = Proof_Context.theory_of ctxt
      val rigid = proposition ctxt name parameters type_signature
  in
    if Pattern.matches thy (Envir.beta_eta_contract (Thm.concl_of th), rigid) then ()
    else error "Witness proof is specialized, merges types, or has a wrong conclusion"
  end;
end;
