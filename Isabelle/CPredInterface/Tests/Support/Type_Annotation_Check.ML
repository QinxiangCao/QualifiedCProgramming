structure Type_Annotation_Check =
struct
  fun same ctxt expected source =
    (case Exn.capture (Syntax.read_term ctxt) source of
      Exn.Res actual => Term.aconv (expected, actual)
    | Exn.Exn exn => if Exn.is_interrupt exn then Exn.reraise exn else false)

  fun render source spans removed =
    let
      fun pieces [] pos = [String.extract (source, pos, NONE)]
        | pieces ((index, (first, last)) :: rest) pos =
            if member (op =) removed index then
              String.substring (source, pos, first - pos) :: pieces rest last
            else pieces rest pos
    in String.concat (pieces (map_index I spans) 0) end

  fun check ctxt directory (name, reference_source, candidate_source, spans) =
    let
      val expected = Syntax.read_term ctxt reference_source
      val actual = Syntax.read_term ctxt candidate_source
      val _ = if Term.aconv (expected, actual) then ()
        else error ("type annotation change altered the fully typed term: " ^ name)
      val removed = Unsynchronized.ref ([]: int list)
      val attempts = Unsynchronized.ref 0
      fun try ids =
        let
          val _ = attempts := !attempts + 1
          val proposed = ids @ !removed
        in
          if same ctxt expected (render candidate_source spans proposed)
          then (removed := proposed; true) else false
        end
      fun reduce [] = ()
        | reduce ids =
            if try ids then ()
            else if length ids = 1 then ()
            else let val (left, right) = chop (length ids div 2) ids
              in reduce left; reduce right end
      val ids = map_index (fn (index, _) => index) spans
      val _ = reduce ids
      fun singles () =
        let
          val previous = length (!removed)
          val _ = List.app (fn index => if member (op =) (!removed) index then ()
            else ignore (try [index])) ids
        in if length (!removed) = previous then () else singles () end
      val _ = singles ()
      val optimized = render candidate_source spans (!removed)
      val _ = if same ctxt expected optimized then () else error "invalid optimized term"
      val remaining = filter_out (member (op =) (!removed)) ids
      val _ = if forall (fn index => not (same ctxt expected
        (render candidate_source spans (index :: !removed)))) remaining
        then () else error "annotation result is not one-deletion minimal"
      val _ = File.write (Path.append directory (Path.basic (name ^ ".txt"))) optimized
    in space_implode "\t" [name, string_of_int (length spans),
        string_of_int (length (!removed)), string_of_int (!attempts), "exact-typed-term", "one-deletion-minimal"] end

  fun run ctxt directory entries =
    let
      fun read text = Syntax.read_term ctxt text
      val _ = if Term.aconv (read "(0::int) = 0", read "(0::nat) = 0")
        then error "typed equality failed to distinguish int and nat" else ()
      val _ = if Term.aconv (read "([]::int list) = []", read "([]::bool list) = []")
        then error "typed equality failed to distinguish list instances" else ()
      val rows = map (check ctxt directory) entries
    in File.write (Path.append directory (Path.basic "TYPE_ANNOTATIONS.tsv"))
      (cat_lines rows ^ "\n") end
end
