(* Controlled residual-goal construction, checked in HOL before refinement. *)
structure CommonAssertion_Subst =
struct
  datatype source_type = Unknown | Source_Nat | Source_Bool | Source_Opaque
    | Source_List of source_type | Source_Option of source_type
    | Source_Product of source_type * source_type
    | Source_String | Source_Vector of term * source_type
    | Source_Vector_Unindexed of source_type
    | Source_Sigma of source_type;

  (* This is an input interface for the source-to-target binder adapter, NOT a
     certifier of caller-supplied type names. The source reference must be
     validated against source export separately; no public tag-setting method. *)
  structure Bindings = Proof_Data
  (
    type T = {state:thm, origins:source_type list, source_reference:string} option;
    fun init _ = NONE;
  );
  fun bind source_reference origins ctxt state =
    if source_reference = "" then error "subst_eqs: absent source reference"
    else Bindings.put (SOME {state=state,origins=origins,source_reference=source_reference}) ctxt;

  fun proposition st = Thm.term_of (Thm.cprem_of st 1);
  fun hyps st = Logic.strip_assums_hyp (proposition st);
  fun conclusion st = Logic.strip_assums_concl (proposition st);
  fun dest_eq p = try (HOLogic.dest_Trueprop #> HOLogic.dest_eq) p;
  fun equality a b = HOLogic.mk_Trueprop (HOLogic.mk_eq (a,b));

  (* Only logical/equality checking of an already fixed residual. No assumption
     from the caller's proof context is imported into this checking context. *)
  fun refine rules desired ctxt st =
    let
      val old = proposition st;
      val clean = Proof_Context.init_global (Proof_Context.theory_of ctxt);
      val rule = Goal.prove_internal clean [Thm.cterm_of clean desired]
        (Thm.cterm_of clean old) (fn prems =>
          Method.insert_tac clean prems 1 THEN
          asm_full_simp_tac (put_simpset HOL_basic_ss clean addsimps rules) 1 THEN
          TRY (blast_tac (put_claset HOL_cs clean) 1));
      val _ = if Thm.prop_of rule aconv Logic.mk_implies (desired,old) then ()
        else error "subst_eqs: unexpected frame instantiation";
      fun check result = if proposition result aconv desired andalso
          Thm.nprems_of result=Thm.nprems_of st then result
        else error "subst_eqs: residual frame mismatch";
    in Thm.bicompose (SOME ctxt) {flatten=false,match=true,incremented=false}
        (false,rule,1) 1 st |> Seq.map check end;

  fun variable (a as Free _, b) =
        if not (Term.exists_subterm (fn t => t aconv a) b) then SOME (a,b)
        else NONE
    | variable (a, b as Free _) =
        if not (Term.exists_subterm (fn t => t aconv b) a) then SOME (b,a)
        else NONE
    | variable _ = NONE;

  fun map_origin f (Source_List A) = Source_List (map_origin f A)
    | map_origin f (Source_Option A) = Source_Option (map_origin f A)
    | map_origin f (Source_Product (A,B)) = Source_Product (map_origin f A,map_origin f B)
    | map_origin f (Source_Vector (n,A)) = Source_Vector (f n,map_origin f A)
    | map_origin f (Source_Vector_Unindexed A) = Source_Vector_Unindexed (map_origin f A)
    | map_origin f (Source_Sigma A) = Source_Sigma (map_origin f A)
    | map_origin _ A = A;

  fun variable_step ctxt origins st =
    let
      val premises = hyps st;
      val selected = get_first (fn (i,p) =>
        case dest_eq p of SOME terms => Option.map (fn v => (i,v)) (variable terms)
        | NONE => NONE) (map_index I premises);
    in case selected of NONE => NONE
      | SOME (i,(a,b)) =>
          let val change = Term.subst_free [(a,b)];
              val remaining = map_index I premises |> filter (fn (j,_) => i<>j) |> map (change o #2);
              val next = Logic.list_implies (remaining, change (conclusion st));
              val labels = map_index I origins |> filter (fn (j,_) => i<>j)
                |> map (map_origin change o #2);
          in SOME (labels, refine [] next ctxt st) end
    end;

  fun args name t = (case strip_comb t of (Const (n,_),ts) =>
    if n=name then SOME ts else NONE | _ => NONE);
  val cons = @{const_name List.Cons};
  val nil_name = @{const_name List.Nil};
  val pair_name = @{const_name Pair};
  val some_name = @{const_name Some};
  val none_name = @{const_name None};
  fun is name t = is_some (args name t);
  fun same_constructor name a b = is name a andalso is name b;
  fun root_candidate a b =
    same_constructor cons a b orelse same_constructor pair_name a b orelse
    same_constructor some_name a b orelse
    (is cons a andalso is nil_name b) orelse (is nil_name a andalso is cons b) orelse
    (is some_name a andalso is none_name b) orelse (is none_name a andalso is some_name b);
  fun type_matches Unknown _ = true
    | type_matches Source_Opaque _ = true
    | type_matches Source_Nat T = T = @{typ nat}
    | type_matches Source_Bool T = T = @{typ bool}
    | type_matches Source_String T = T = @{typ string}
    | type_matches (Source_List A) (Type (n,[T])) = n = @{type_name list} andalso type_matches A T
    | type_matches (Source_Option A) (Type (n,[T])) = n = @{type_name option} andalso type_matches A T
    | type_matches (Source_Product (A,B)) (Type (n,[S,T])) =
        n = @{type_name prod} andalso type_matches A S andalso type_matches B T
    | type_matches (Source_Vector (_,A)) (Type (n,[T])) = n = @{type_name list} andalso type_matches A T
    | type_matches (Source_Vector_Unindexed A) (Type (n,[T])) = n = @{type_name list} andalso type_matches A T
    | type_matches (Source_Sigma _) (Type (n,[_,_])) = n = @{type_name prod}
    | type_matches _ _ = false;
  val inject_rules = @{thms list.inject prod.inject option.inject Suc_inject};
  fun stuck t = (case Term.head_of t of Free _ => true | Var _ => true | _ => false);

  fun require_vector ctxt st index value =
    let
      val c = Const (@{const_name vector_wf}, @{typ nat} --> fastype_of value --> @{typ bool});
      val wanted = HOLogic.mk_Trueprop (c $ index $ value);
      val clean = Proof_Context.init_global (Proof_Context.theory_of ctxt);
    in Goal.prove_internal clean (map (Thm.cterm_of clean) (hyps st))
      (Thm.cterm_of clean wanted) (fn prems =>
        Method.insert_tac clean prems 1 THEN
        asm_full_simp_tac (put_simpset HOL_basic_ss clean addsimps
          @{thms vector_wf_def length_Cons Suc_inject}) 1)
    end;

  (* One injection traverses the common constructor spine before any further
     variable substitution. Source injection returns deepest/rightmost first. *)
  fun leaves ctxt st ty a b =
    if a aconv b then []
    else if stuck a orelse stuck b then [(ty,a,b)]
    else let
      fun ordinary name tys =
        (case (args name a,args name b) of
          (SOME xs,SOME ys) =>
            if length xs=length tys andalso length ys=length tys then
              rev (map2 (fn T => fn (x,y) => leaves ctxt st T x y) tys (xs ~~ ys)) |> flat
            else error "subst_eqs: constructor arity mismatch"
        | _ => [(ty,a,b)]);
      fun nat_view t = is @{const_name Suc} t orelse
        (case try HOLogic.dest_number t of SOME (_,0) => true | _ => false) orelse
        stuck t orelse (case args @{const_name Groups.plus} t of
          SOME [x,_] => stuck x | _ => false);
    in case ty of
      Source_List A => ordinary cons [A,Source_List A]
    | Source_Option A => ordinary some_name [A]
    | Source_Product (A,B) => ordinary pair_name [A,B]
    | Source_Nat => if nat_view a andalso nat_view b then
        ordinary @{const_name Suc} [Source_Nat]
      else error "subst_eqs: unregistered source natural constructor view"
    | Source_String => ordinary cons [Source_Opaque,Source_String]
    | Source_Vector (index,A) =>
        (case (args cons a,args cons b) of
          (SOME [x,xs],SOME [y,ys]) =>
            let
              val tail_index = (case args @{const_name Suc} index of
                  SOME [n] => n
                | _ => (case try HOLogic.dest_number index of
                    SOME (_,n) => if n>0 then HOLogic.mk_number @{typ nat} (n-1)
                      else error "subst_eqs: invalid zero-length cons origin"
                  | NONE => error "subst_eqs: missing Vector constructor index view"));
              val _ = require_vector ctxt st index a;
              val _ = require_vector ctxt st index b;
              val pair_left = HOLogic.mk_prod (tail_index,xs);
              val pair_right = HOLogic.mk_prod (tail_index,ys);
              val tail = if xs aconv ys then [] else
                [(Source_Sigma (Source_Vector (tail_index,A)),pair_left,pair_right)];
            in tail @ leaves ctxt st A x y end
        | _ => [(ty,a,b)])
    | Source_Vector_Unindexed _ => error "subst_eqs: Vector index binding needs refresh"
    | Source_Opaque => if stuck a orelse stuck b then [(ty,a,b)]
        else error "subst_eqs: missing opaque-leaf constructor receipt"
    | Unknown => error "subst_eqs: missing nested source type origin"
    | _ => [(ty,a,b)]
    end;

  fun injection_step ctxt origins st =
    let
      val premises = hyps st;
      fun scan [] = NONE
        | scan ((i,p)::rest) =
            (case dest_eq p of NONE => scan rest
            | SOME (a,b) => if a aconv b then scan rest else
                let
                  val ty = nth origins i;
                  val eligible = (case ty of
                      Source_List _ => (is cons a orelse is nil_name a) andalso
                        (is cons b orelse is nil_name b)
                    | Source_Option _ => (is some_name a orelse is none_name a) andalso
                        (is some_name b orelse is none_name b)
                    | Source_Product _ => same_constructor pair_name a b
                    | Unknown => if root_candidate a b then
                        error ("subst_eqs: missing source type origin at premise " ^ string_of_int i)
                      else false
                    | _ => false);
                  val needs_view = (case ty of Source_List _ => true
                    | Source_Product _ => true | Source_Option _ => true | _ => false);
                in if not eligible then
                  if needs_view andalso not (stuck a orelse stuck b) then
                    error "subst_eqs: unregistered source constructor view"
                  else scan rest
                else
                  let
                    val clash = (is cons a andalso is nil_name b) orelse
                      (is nil_name a andalso is cons b) orelse
                      (is some_name a andalso is none_name b) orelse
                      (is none_name a andalso is some_name b);
                    val remaining = map_index I premises |> filter (fn (j,_) => i<>j) |> map #2;
                    val labels = map_index I origins |> filter (fn (j,_) => i<>j) |> map #2;
                  in if clash then
                    let val clean = Proof_Context.init_global (Proof_Context.theory_of ctxt);
                        val rule = Goal.prove_internal clean [] (Thm.cterm_of clean (proposition st))
                          (fn _ => asm_full_simp_tac (put_simpset HOL_basic_ss clean addsimps
                            @{thms list.distinct option.distinct}) 1);
                    in SOME ([],Thm.bicompose (SOME ctxt)
                      {flatten=false,match=true,incremented=false} (false,rule,0) 1 st) end
                  else
                    let val parts = leaves ctxt st ty a b;
                        val desired = Logic.list_implies
                          (remaining @ map (fn (_,x,y) => equality x y) parts,conclusion st);
                    in if null parts then scan rest else
                      SOME (labels @ map #1 parts,refine inject_rules desired ctxt st) end
                  end
                end);
    in scan (rev (map_index I premises)) end;

  fun run_inner_states ctxt origins initial =
    let
      val _ = if length origins = length (hyps initial) then ()
        else error "subst_eqs: source binding arity mismatch";
      val _ = List.app (fn (origin,p) => case dest_eq p of
          SOME (a,_) => if type_matches origin (fastype_of a) then ()
            else error "subst_eqs: source/target type binding mismatch"
        | NONE => ()) (origins ~~ hyps initial);
      fun loop labels st =
        if Thm.nprems_of st=0 then Seq.single ([],st) else
        (case variable_step ctxt labels st of
          SOME (next,results) => Seq.maps (loop next) results
        | NONE => (case injection_step ctxt labels st of NONE => Seq.single (labels,st)
          | SOME (next,results) => Seq.maps (loop next) results));
    in loop origins initial end;

  fun run_inner ctxt origins initial = Seq.map #2 (run_inner_states ctxt origins initial);

  fun invoke (ctxt,st) =
    if Thm.nprems_of st=0 then Seq.single (ctxt,st) else
    let
      val labels = (case Bindings.get ctxt of
          SOME entry => if Thm.eq_thm (#state entry,st) then #origins entry
            else error "subst_eqs: stale source occurrence bindings"
        | NONE => map_index (fn (i,_) =>
            case CommonAssertion_Vector_Origin.origin ctxt st i of
              CommonAssertion_Vector_Origin.Vector_Sigma => Source_Sigma Source_Opaque
            | _ => Unknown) (hyps st));
      val ({context=inner_ctxt,params,...},inner) = Subgoal.focus_params ctxt 1 NONE st;
      val parameter_terms = map (Thm.term_of o #2) params;
      val focused_labels = map (map_origin (fn t => Term.subst_bounds (rev parameter_terms,t))) labels;
      fun export_type (Source_Vector (n,A)) =
            if Term.exists_subterm (fn t => member (op aconv) parameter_terms t) n then
              Source_Vector_Unindexed (export_type A)
            else Source_Vector (n,export_type A)
        | export_type (Source_List A) = Source_List (export_type A)
        | export_type (Source_Option A) = Source_Option (export_type A)
        | export_type (Source_Product (A,B)) = Source_Product (export_type A,export_type B)
        | export_type (Source_Sigma _) = Source_Sigma Source_Opaque
        | export_type A = A;
      fun restore (origins,result) =
        Subgoal.retrofit inner_ctxt ctxt params [] 1 result st |> Seq.map (fn outer =>
          if Thm.eq_thm (outer,st) then (ctxt,st) else
          let val next_ctxt = if Thm.nprems_of result=0 then Bindings.put NONE ctxt
              else bind (case Bindings.get ctxt of
                  SOME entry => #source_reference entry ^ "/subst"
                | NONE => "generated-vector-sigma-or-untyped-context/subst")
                (map export_type origins) ctxt outer;
          in (next_ctxt,outer) end);
    in Seq.maps restore (run_inner_states inner_ctxt focused_labels inner) end;

  fun run ctxt st = Seq.map #2 (invoke (ctxt,st));
end;
