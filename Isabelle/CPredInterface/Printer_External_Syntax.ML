(* Local input spellings for source-declared external terms. *)
structure Printer_External_Syntax =
struct
  fun read ctxt text =
    let
      val term = Syntax.read_term ctxt text;
      val unknown = filter_out (Variable.is_fixed ctxt o fst) (Term.add_frees term []);
      val _ = if null unknown then () else error ("Unbound external symbol: " ^ text);
    in term end;

  fun check ctxt texts = List.app (ignore o read ctxt) texts;

  fun normal t = Envir.beta_eta_contract t;
  fun same ctxt (left, right) =
    Term.aconv_untyped (normal left, normal right) andalso
    Sign.typ_instance (Proof_Context.theory_of ctxt) (fastype_of left, fastype_of right) andalso
    Sign.typ_instance (Proof_Context.theory_of ctxt) (fastype_of right, fastype_of left);

  fun bind entries lthy =
    let
      (* Resolve every target before installing any new source spelling. *)
      val targets = map (fn (name, text) => (name, read lthy text)) entries;
      fun install (name, term) ctxt =
        (case try (Syntax.read_term ctxt) name of
          SOME current => if same ctxt (current, term) then ctxt else declare (name, term) ctxt
        | NONE => declare (name, term) ctxt)
      and declare (name, term) ctxt =
        let
          val spelling = String.translate (fn #"_" => "'_" | c => str c) name;
          val mixfix = Mixfix (Input.string spelling, [], 1000, Position.no_range);
        in snd (Local_Theory.abbrev Syntax.mode_input
          ((Binding.name ("qcp_external_" ^ name), mixfix), term) ctxt) end;
    in fold install targets lthy end;
end;
