structure Subst_Source_Fixture =
struct
  (* Generated from a successful Rocq type check. Source fixture only. *)
  val evidence_digest = "3f203945b7f9371e0fe549e7a19b0ceb8521c44478fa5e5e1e8c6729575b7c16";
  fun bind_list ctxt st =
    let val hs = CommonAssertion_Subst.hyps st;
        val _ = if length hs=1 then () else error "source fixture binder count mismatch";
        val (a,b) = HOLogic.dest_eq (HOLogic.dest_Trueprop (hd hs));
        val _ = if CommonAssertion_Subst.same_constructor
          @{const_name List.Cons} a b andalso fastype_of a = @{typ "nat list"}
          then () else error "source fixture target shape mismatch";
    in CommonAssertion_Subst.bind
      ("SUBST_SOURCE_OBSERVATIONS:list-direction:" ^ evidence_digest)
      [CommonAssertion_Subst.Source_List CommonAssertion_Subst.Source_Nat] ctxt st end;
end;
