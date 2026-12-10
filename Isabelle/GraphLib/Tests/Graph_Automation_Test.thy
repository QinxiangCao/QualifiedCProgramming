theory Graph_Automation_Test
  imports "GraphLib.Graph_Syntax"
begin

ML \<open>
  fun execute ctxt name goal =
    let
      val (method, _) = Method.read_closure_input ctxt (Input.string name);
      val st = Goal.init (Thm.cterm_of ctxt goal);
    in #2 (Seq.the_result "Graph method failed"
      (Method.evaluate method ctxt [] (ctxt, st))) end;
  val goal = Syntax.read_prop @{context}
    "(P :: nat \<Rightarrow> bool) (x :: nat) \<and> P (y :: nat)";
  val ctxt = Variable.declare_term goal @{context};
  fun check name =
    let
      val result = execute ctxt name goal;
      val prems = Thm.prems_of result;
      val _ = if length prems = 2 then () else
        error "Equality split must retain two unsolved conjunctions";
      val terms = map (HOLogic.dest_Trueprop o Logic.strip_assums_concl) prems;
      val [a, b] = HOLogic.dest_conj (hd terms);
      val [c, d] = HOLogic.dest_conj (nth terms 1);
      val _ = if a aconv b then () else error "Equality branch did not substitute";
      val _ = if not (c aconv d) then () else error "Inequality branch lost independent operands";
    in () end;
  val _ = check "destruct_equality_impl x y";
  val _ = check "destruct_equality x y";
\<close>

end
