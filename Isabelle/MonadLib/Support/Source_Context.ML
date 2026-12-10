(* The source has a separate named-hypothesis context in each residual goal.
   Isar cases carry those contexts without inventing proofs of pending guards. *)
structure Monad_Source_Context =
struct
val marker = ("monad_source_context", 0);
datatype reference = Existing of string | Pending of term | Deleted;
type entry = {name: string, rank: int list, reference: reference};
type environment = entry list;
fun rank_string rank = space_implode "." (map string_of_int rank);
fun read_rank text = map (the o Int.fromString) (String.tokens (fn c => c = #".") text);
fun marker_entries ctxt =
  (case Vartab.lookup (Variable.binds_of ctxt) marker of
    NONE => []
  | SOME (_, value) => HOLogic.dest_list value |> map (fn item =>
      let val (name, rest) = HOLogic.dest_prod item;
          val (actual, rank) = HOLogic.dest_prod rest;
          val target = HOLogic.dest_string actual
      in {name = HOLogic.dest_string name, rank = read_rank (HOLogic.dest_string rank),
          reference = if target = "" then Deleted else Existing target}: entry end));
fun name_of ({name, ...}: entry) = name;
fun rank_of ({rank, ...}: entry) = rank;
fun update entry entries = entry :: filter (fn old => name_of old <> name_of entry) entries;
fun environment ctxt =
  let
    val inherited = marker_entries ctxt;
    val facts = Proof_Context.facts_of ctxt;
    val space = Facts.space_of facts;
    val case_names = map #1 (Proof_Context.dest_cases NONE ctxt);
    val reserved = ["assms", "prems", "hyps", "this"] @ case_names;
    val local_facts = Facts.dest_static false [Global_Theory.facts_of (Proof_Context.theory_of ctxt)] facts;
    val ordinary = local_facts |> map_filter (fn (actual, thms) =>
      let val name = Long_Name.base_name actual
      in if length thms <> 1 orelse member (op =) reserved name then NONE else
        SOME ({name = name, rank = [#serial (Name_Space.the_entry space actual)],
          reference = Existing actual}: entry) end)
      |> sort (list_ord int_ord o apply2 rank_of)
      |> (fn entries => fold update entries []);
  in fold update inherited ordinary end;
fun find name entries = find_first (fn entry => name_of entry = name) entries;
fun fact_of ctxt ({reference = Existing actual, ...}: entry) = Proof_Context.get_thm ctxt actual
  | fact_of _ _ = raise Match;
fun selected ctxt name =
  let val entries = environment ctxt
  in case find name entries of
       SOME entry => (entry, fact_of ctxt entry, entries)
     | NONE =>
         let val thm = Proof_Context.get_thm ctxt name;
             val entry = {name = name, rank = [serial ()], reference = Existing name}: entry
         in (entry, thm, update entry entries) end
  end;
fun actual_name ctxt name =
  (case find name (marker_entries ctxt) of
    SOME {reference = Existing actual, ...} => actual
  | SOME _ => error ("Source hypothesis has been cleared: " ^ name)
  | NONE => name);
fun active_facts ctxt = environment ctxt
  |> sort (rev_order o list_ord int_ord o apply2 rank_of)
  |> map_filter (fn entry => Option.map (pair (name_of entry)) (try (fact_of ctxt) entry));
fun proof_facts ctxt =
  let
    val names = map name_of (marker_entries ctxt);
    val local_facts = Facts.dest_static false [Global_Theory.facts_of (Proof_Context.theory_of ctxt)]
      (Proof_Context.facts_of ctxt);
    val shadowed = local_facts |> filter (fn (name, _) => member (op =) names (Long_Name.base_name name)) |> maps #2;
    val ambient = Assumption.all_prems_of ctxt |> filter (fn th => not (exists (fn old => Thm.eq_thm_prop (th, old)) shadowed));
  in Thm.merge_thms (map #2 (active_facts ctxt), ambient) end;

fun encode entries =
  let fun item ({name, rank, reference}: entry) =
        let val actual = (case reference of Existing s => s | Deleted => "" | Pending _ => raise Match)
        in HOLogic.mk_prod (HOLogic.mk_string name,
          HOLogic.mk_prod (HOLogic.mk_string actual, HOLogic.mk_string (rank_string rank))) end
  in HOLogic.mk_list (HOLogic.mk_prodT (HOLogic.stringT,
      HOLogic.mk_prodT (HOLogic.stringT, HOLogic.stringT))) (map item entries) end;
fun pending name prop entries =
  let val old = the (find name entries)
  in update {name = name, rank = rank_of old, reference = Pending prop} entries end;
fun deleted name entries =
  let val old = the (find name entries)
  in update {name = name, rank = rank_of old, reference = Deleted} entries end;
fun assertion name condition next entries =
  let val old = the (find name entries);
      val fresh = hd (Name.variant_list (map name_of entries) ["Hcondition"]);
      val pre = {name = fresh, rank = rank_of old @ [0], reference = Pending condition}: entry;
      val post = {name = name, rank = rank_of old @ [1], reference = Pending next}: entry
  in update post (update pre entries) end;

(* Install named case fields for pending source hypotheses. Existing Isar facts
   remain immutable proof snapshots; source-name resolution uses the case view. *)
fun cases ctxt environments st =
  let
    val used = map #1 (Proof_Context.dest_cases NONE ctxt) @ map name_of (environment ctxt);
    val wanted = "step" :: map (fn i => "condition" ^ string_of_int i) (1 upto (length environments - 1));
    val names = Name.variant_list used wanted;
    val props = take (length environments) (Thm.prems_of st);
    fun match_prop expected actual = Pattern.matches (Proof_Context.theory_of ctxt) (expected, actual);
    fun prepare (case_name, (entries, prop)) =
      let
        val params = Logic.strip_params prop;
        val fixed = map_index (fn (i, (_, T)) => Free ("source_case_parameter_" ^ string_of_int i, T)) params;
        val hyps = map (fn hyp => Term.subst_bounds (rev fixed, hyp)) (Logic.strip_assums_hyp prop);
        val pending = entries |> filter (fn {reference, ...} => case reference of Pending _ => true | _ => false)
          |> sort (rev_order o list_ord int_ord o apply2 rank_of);
        fun assign actual (names, remaining) =
          (case find_first (fn {reference = Pending expected, ...} => match_prop expected actual | _ => false) remaining of
            NONE => ("prems" :: names, remaining)
          | SOME entry => (name_of entry :: names,
              filter (fn other => name_of other <> name_of entry) remaining));
        val (hyp_names, missing) = fold_rev assign hyps ([], pending);
        val _ = if null missing then () else error ("Missing source case fields: " ^ commas (map name_of missing));
        fun materialize ({name, rank, reference}: entry) =
          {name = name, rank = rank,
           reference = case reference of Pending _ => Existing (case_name ^ "." ^ name) | other => other}: entry;
        val resolved = map materialize entries
      in (((case_name, hyp_names), []), resolved) end;
    val prepared = map prepare (names ~~ (environments ~~ props));
    val raw = Rule_Cases.make_nested ctxt (Thm.prop_of st) (Thm.prop_of st) (map #1 prepared);
    fun attach ((name, SOME (Rule_Cases.Case {fixes, assumes, binds, cases})), entries) =
          let val data = fold_rev (fn (_, T) => fn body => Abs ("_", T, body)) fixes (encode entries)
          in (name, SOME (Rule_Cases.Case {fixes = fixes, assumes = assumes,
               binds = (marker, SOME data) :: binds, cases = cases})) end
      | attach ((name, NONE), _) = (name, NONE)
  in map attach (raw ~~ map #2 prepared) end;
end;
