theory Container_Branches_Test
  imports MonadLib.ListMonad
begin

lemma option_dictionary:
  "Monad.bind option_monad (Some (2::int)) (\<lambda>x. Some (x+1)) = Some 3"
  "Monad.ret option_monad (2::int) = Some 2"
  "FMap.fmap option_fmap ((+) (1::int)) (Some 2) = Some 3"
  "Monad.bind option_monad (None::int option) (\<lambda>x. Some (x+1)) = None"
  by (simp_all add: option_monad_def option_fmap_def option_map_def)

lemma list_dictionary:
  "Monad.bind list_monad [1::int,2] (\<lambda>x. [x,x]) = [1,1,2,2]"
  "Monad.ret list_monad (1::int) = [1]"
  by (simp_all add: list_monad_def)

lemma option_traversal:
  "OptionTraversal.mapM (\<lambda>x::int. Some (x+1)) [1,2] = Some [2,3]"
  "OptionTraversal.mapM (\<lambda>x::int. if x=2 then None else Some x) [1,2,3] = None"
  "OptionTraversal.mapM (\<lambda>x::int. Some x) [] = Some []"
  by simp_all

interpretation Lists: MonadTraversal_Operations "\<lambda>xs::int list. [xs]"
  "\<lambda>xs f. concat (map f xs)" "\<lambda>xs f. concat (map f xs)" .

lemma generic_traversal_not_option_only:
  "Lists.mapM (\<lambda>x::int. [x,x+1]) [1,2] = [[1,2],[1,3],[2,2],[2,3]]"
  by simp

interpretation Arbitrary: MonadTraversal_Operations "length :: int list \<Rightarrow> nat"
  "\<lambda>(x::bool) f. 7" "\<lambda>(n::nat) f. n" .

lemma no_hidden_monad_laws:
  "Arbitrary.mapM (\<lambda>x::int. True) [] = 0"
  "Arbitrary.mapM (\<lambda>x::int. True) [1,2] = 7"
  by simp_all

context includes optprog_scope
begin
lemma option_map_syntax: "MAP (x+1) FOR x IN Some (2::int) = Some 3"
  by (simp add: option_map_def)
end

context includes listprog_scope
begin
lemma list_syntax:
  "MAP (x+1) FOR x IN [1::int,2] = [2,3]"
  "CHOOSE {[1::int] | [2] | [3]} = [1,2,3]"
  "CHOOSE {[1::int] | [2] | [3] | [4] | [5] | [6]} = [1,2,3,4,5,6]"
  by simp_all
end

lemma option_method_residual:
  "Option.bind (Some x) f = y \<Longrightarrow> Option.bind None g = None \<and> f x = y"
  apply simpl_option_monad
  ML_val \<open>
    val st = #goal (Proof.goal (Toplevel.proof_of @{Isar.state}));
    val ps = Thm.prems_of st;
    val _ = if length ps = 1 then () else error "Unexpected residual-goal count";
    val names = Term.add_const_names (hd ps) [];
    val _ = if member (op =) names @{const_name Option.bind}
      then error "Constructor-headed bind was not rewritten" else ();
  \<close>
  by simp

lemma option_method_noop: "(P::bool) \<Longrightarrow> P"
  apply simpl_option_monad
  by assumption

ML \<open>
  val thy = @{theory};
  val space = Facts.space_of (Global_Theory.facts_of thy);
  val selected = ["OptionBasic", "OptionMonad", "ListBasic", "ListMonad"];
  val facts = Global_Theory.all_thms_of thy false |> filter (fn ((name, _), _) =>
    member (op =) selected (Long_Name.base_name
      (#theory_long_name (Name_Space.the_entry space name))));
  val _ = if null (Thm_Deps.all_oracles (map #2 facts)) then ()
    else error "Option/List facts have oracle dependencies";
  val _ = List.app (fn ((name, _), th) =>
    if not (null (Thm.hyps_of th)) then error ("Undischarged hypothesis: " ^ name)
    else if String.isSuffix "_def" name andalso Thm.nprems_of th <> 0
      then error ("Definition with law premises: " ^ name) else ()) facts;
\<close>

end
