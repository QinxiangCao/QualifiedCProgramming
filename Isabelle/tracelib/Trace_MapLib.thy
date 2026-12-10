theory Trace_MapLib
  imports AUXLib.Equality_Decision
begin

definition t_empty :: "'v \<Rightarrow> 'k \<Rightarrow> 'v" where
  "t_empty v = (\<lambda>_. v)"

context EqDec_Operations
begin

definition t_set :: "('a \<Rightarrow> 'v) \<Rightarrow> 'a \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> 'v" where
  "t_set m k v = (\<lambda>k'. if eq_dec D k k' then v else m k')"

abbreviation map_update_notation :: "'a \<Rightarrow> 'v \<Rightarrow> ('a\<Rightarrow>'v) \<Rightarrow> 'a\<Rightarrow>'v" where
  "map_update_notation k v m \<equiv> t_set m k v"

local_setup \<open>fn lthy =>
  let
    fun selected name = Proof_Context.read_const {proper=false,strict=false} lthy name
      |> Assumption.export_term lthy (Local_Theory.target_of lthy);
    val syntax =
      [(selected "t_empty", Mixfix (Input.string "'_' '!->' _", [100], 100, Position.no_range)),
       (selected "map_update_notation", Mixfix (Input.string "_ '!->' _ ';' _", [101,101,100], 100, Position.no_range))];
    val declaration = Morphism.entity (Proof_Context.generic_notation true Syntax.mode_default syntax);
  in Bundle.bundle {open_bundle=false}
    (Binding.name "trace_map_scope", Attrib.internal_declaration Position.none declaration) [] lthy end\<close>

end

end
