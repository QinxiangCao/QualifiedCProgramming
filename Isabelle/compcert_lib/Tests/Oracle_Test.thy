theory Oracle_Test
  imports CompCert_Lib.Integers
begin

text \<open>
  The production closure must not contain generated Quickcheck facts backed by
  @{text Pure.skip_proof}.  Test-only datatype plugins are deliberately outside
  this owner filter.
\<close>

ML \<open>
  val thy = @{theory};
  val space = Facts.space_of (Global_Theory.facts_of thy);
  fun production_fact ((name, _), _) =
    String.isPrefix "CompCert_Lib."
      (#theory_long_name (Name_Space.the_entry space name));
  val affected =
    Global_Theory.all_thms_of thy false
    |> filter production_fact
    |> map_filter (fn ((name, index), thm) =>
         let
           val oracles = Thm_Deps.all_oracles [thm];
         in
           if null oracles then NONE
           else SOME (name, index, map (#1 o #1) oracles)
         end);
  val _ =
    if null affected then ()
    else
      error ("CompCert_Lib production facts depend on oracles: " ^
        commas (map (fn (name, index, oracles) =>
          name ^ "(" ^ Int.toString index ^ "):" ^ commas oracles) affected));
\<close>

end
