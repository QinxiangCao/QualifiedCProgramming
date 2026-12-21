import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev charArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray
private noncomputable abbrev charPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharPtrArray2
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



set_option maxHeartbeats 700000
set_option maxErrors 1000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Str
export SimpleC.stdlib.string_lib (c_string string_length valid_string)
end Str
private theorem cstring_length (w : List Int) : Zlength (Str.c_string w)=Zlength w+1 := by rw[Str.c_string,Zlength_app];rfl
private theorem cstring_nonzero (w : List Int) (i : Int) (hi : 0  ≤  i ∧ i  ≤  Zlength w)
    (hn : Znth i (Str.c_string w) 0 ≠ 0) : i  <  Zlength w ∧ Znth i (Str.c_string w) 0=Znth i w 0 := by
  have hb : i  <  Zlength w := by
    by_contra h
    have he : i=Zlength w := by omega
    rw[he,Str.c_string,nth_snoc_last] at hn
    exact hn rfl
  exact ⟨hb,nth_app_left w [0] i 0 ⟨hi.1,hb⟩⟩
private theorem graph_complete (g : List (List Int)) (n : Int) (next prev used : List Int)
    (hn : n=Zlength g) (hg : GraphBuildState g n next prev used) : EncodesGraph g next prev used := by
  have h:=hg.2
  rw[sublist_self g n hn] at h
  exact h
private theorem defaults_bounded (xs : List Int) (i : Int) (hx : BoundedGraphArray xs) (hi : 0  ≤  i ∧ i  <  26) :
    -1  ≤  Znth i xs 0 ∧ Znth i xs 0  <  26 := by
  have hd:=Znth_indep xs i (-1) 0 (by rw[hx.1];exact hi)
  rw[← hd];exact hx.2 i hi
private theorem edge_equiv_zero (words : List (List Int)) (next prev used : List Int) (a b : Int)
    (he : EncodesGraph words next prev used) (ha : 0  ≤  a ∧ a  <  26) (hb : 0  ≤  b ∧ b  <  26) :
    Znth a next 0=b ↔ Znth b prev 0=a := by
  rw[← Znth_indep next a (-1) 0 (by rw[he.2.1.1];exact ha),← Znth_indep prev b (-1) 0 (by rw[he.2.2.1.1];exact hb)]
  exact (he.2.2.2.2.2.1 a b ha hb).trans (he.2.2.2.2.2.2 a b ha hb).symm
private theorem word_updated_existing (g : List (List Int)) (z i last x : Int) (next prev used seen : List Int)
    (hs : WordScanState g z i next prev used seen last) (hi : 0  ≤  i ∧ i  <  Zlength (Znth z g []))
    (hl : 0  ≤  last ∧ last  <  26) (hx : 0  ≤  x ∧ x  <  26)
    (hchar : Znth i (Znth z g []) 0=97+x) (hn : Znth last next 0=x) (hseen : Znth x seen 0=0) :
    WordScanState g z (i+1) (replace_Znth last x next) (replace_Znth x last prev) (replace_Znth x 1 used) (replace_Znth x 1 seen) x := by
  have he:=hs.2.1
  have hnd:=Znth_indep next last (-1) 0 (by rw[he.2.1.1];exact hl)
  have hp:=(edge_equiv_zero _ next prev used last x he hl hx).mp hn
  have hedge:=(he.2.2.2.2.2.1 last x hl hx).mp (hnd.trans hn)
  have hu:=(he.2.2.2.2.1 x hx).mpr (adjacent_used _ _ _ hedge).2
  have h1 : replace_Znth last x next=next := by rw[← hn,replace_Znth_Znth]
  have h2 : replace_Znth x last prev=prev := by rw[← hp,replace_Znth_Znth]
  have h3 : replace_Znth x 1 used=used := by rw[← hu,replace_Znth_Znth]
  rw[h1,h2,h3]
  exact word_step_existing g z i last x next prev used seen hi hl hx hs hchar (hnd.trans hn) hseen
private theorem restore_row (words n z row : Int) (rows : List (List Int)) (w : List Int)
    (hz : 0  ≤  z ∧ z  <  n) (hr : Znth z rows []=Str.c_string w) :
    letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
    ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full row (Zlength w+1) (Str.c_string w) **
    ((words+z*sizeof(PTR)) # Ptr |-> row) ** naive_C_Rules.CharPtrArray2.missing_i words n z row rows |--
    naive_C_Rules.CharPtrArray2.full words n rows := by
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hm:=naive_C_Rules.CharPtrArray2.missing_i_merge_to_full words z n row rows (Znth z rows []) hz
  change (((words+z*sizeof(PTR)) # Ptr |-> row) ** ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full row (Zlength (Znth z rows [])) (Znth z rows []) ** naive_C_Rules.CharPtrArray2.missing_i words n z row rows |-- naive_C_Rules.CharPtrArray2.full words n (replace_Znth z (Znth z rows []) rows)) at hm
  rw[replace_Znth_Znth,hr,cstring_length] at hm
  sep_apply hm
  cancel
private theorem empty_output (out : Int) : ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64 |--
    ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out 0 [] ** ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out 0 64 := by
  have he:=({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full_empty out 0
  have heq:({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out 0 []=emp:=by
    funext heap
    exact propext ⟨fun h=>(he.1 heap h).2,fun h=>he.2 heap ⟨rfl,h⟩⟩
  rw[heq]
  sep_apply (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full_to_undef_seg out 64)
  cancel

private noncomputable def canonical_solver_safety_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z  <  n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last  <  26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "c" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z  <  n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last  <  26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "c" ) )) # Int |->_)
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
)

theorem proof_of_solver_safety_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_safety_wit_13 := by
  change canonical_solver_safety_wit_13
  unfold canonical_solver_safety_wit_13
  right
  intro g rows n words out next_l prev_l used_l seen_l saved_s z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hws:=H19
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H20
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hlen:=hwb.1.2
  have hp0 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_25 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int))  <  (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z  <  n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last  <  26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int))  <  (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z  <  n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last  <  26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

theorem proof_of_solver_safety_wit_25 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_safety_wit_25 := by
  change canonical_solver_safety_wit_25
  unfold canonical_solver_safety_wit_25
  right
  intro g rows n words out next_l prev_l used_l seen_l saved_s z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35
  have hws:=H33
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H34
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hlen:=hwb.1.2
  have hp0 : ((i + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_27 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z  <  n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last  <  26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z  <  n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last  <  26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

theorem proof_of_solver_safety_wit_27 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_safety_wit_27 := by
  change canonical_solver_safety_wit_27
  unfold canonical_solver_safety_wit_27
  right
  intro g rows n words out next_l prev_l used_l seen_l saved_s z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36
  have hws:=H34
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H35
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hlen:=hwb.1.2
  have hp0 : ((i + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_29 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z  <  n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last  <  26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z  <  n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last  <  26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

theorem proof_of_solver_safety_wit_29 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_safety_wit_29 := by
  change canonical_solver_safety_wit_29
  unfold canonical_solver_safety_wit_29
  right
  intro g rows n words out next_l prev_l used_l seen_l saved_s z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35
  have hws:=H33
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H34
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hlen:=hwb.1.2
  have hp0 : ((i + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_31 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int))  <  (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z  <  n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last  <  26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int))  <  (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z  <  n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last  <  26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

theorem proof_of_solver_safety_wit_31 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_safety_wit_31 := by
  change canonical_solver_safety_wit_31
  unfold canonical_solver_safety_wit_31
  right
  intro g rows n words out next_l prev_l used_l seen_l saved_s z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hws:=H32
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H33
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hlen:=hwb.1.2
  have hp0 : ((i + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_33 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last  <  (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z  <  n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last  <  26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last  <  (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z  <  n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last  <  26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”
)

theorem proof_of_solver_safety_wit_33 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_safety_wit_33 := by
  change canonical_solver_safety_wit_33
  unfold canonical_solver_safety_wit_33
  right
  intro g rows n words out next_l prev_l used_l seen_l saved_s z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  have hws:=H30
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H31
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hlen:=hwb.1.2
  have hp0 : ((i + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_1
  right
  intro g rows n H1 H2 H3 H4 H5 H6 H7 H8
  have hinit:InitState [] [] (List.replicate 26 0):=⟨rfl,(by intro k hk;rw[Zlength_nil] at hk;omega),(by intro k hk;rw[Zlength_nil] at hk;omega),zero_state⟩
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (InitState (@List.nil Int) (@List.nil Int) ((@repeat_Z Int) ((0 : Int)) (26))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX))) := by
    intro k hk;have hw:=H4 k (by omega);have hr:=H8 k hk;exact ⟨⟨⟨hw,hr.1.1⟩,hr.1.2⟩,hr.2⟩
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp4,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i  <  26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (naive_C_Rules.IntArray.seg ( &( "next" ) ) (0 : Int) (i + 1) (next_prefix ++ ((-1) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "next" ) ) (i + 1) 26)
  ** (naive_C_Rules.IntArray.seg ( &( "prev" ) ) (0 : Int) (i + 1) (prev_prefix ++ ((-1) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "prev" ) ) (i + 1) 26)
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_prefix_2 : (List Int), EX prev_prefix_2 : (List Int), EX used_l_2 : (List Int),
  “ (Pre g) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 26) ” &&
  “ (((@Zlength Int) (next_prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (prev_prefix_2)) = (i + 1)) ” &&
  “ (InitState next_prefix_2 prev_prefix_2 used_l_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.seg ( &( "next" ) ) (0 : Int) (i + 1) next_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "next" ) ) (i + 1) 26)
  ** (naive_C_Rules.IntArray.seg ( &( "prev" ) ) (0 : Int) (i + 1) prev_prefix_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "prev" ) ) (i + 1) 26)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i  <  26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  TT && emp 
|--
  “ (InitState (next_prefix ++ ((-1) :: (@List.nil Int))) (prev_prefix ++ ((-1) :: (@List.nil Int))) used_l) ” &&
  “ (((@Zlength Int) ((prev_prefix ++ ((-1) :: (@List.nil Int))))) = (i + 1)) ” &&
  “ (((@Zlength Int) ((next_prefix ++ ((-1) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro g rows n next_prefix prev_prefix used_l i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hinit:=init_snoc next_prefix prev_prefix used_l H13
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (InitState (next_prefix ++ ((-1) :: (@List.nil Int))) (prev_prefix ++ ((-1) :: (@List.nil Int))) used_l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) ((prev_prefix ++ ((-1) :: (@List.nil Int))))) = (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) ((next_prefix ++ ((-1) :: (@List.nil Int))))) = (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.seg ( &( "next" ) ) (0 : Int) i next_prefix)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "next" ) ) i 26)
  ** (naive_C_Rules.IntArray.seg ( &( "prev" ) ) (0 : Int) i prev_prefix)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "prev" ) ) i 26)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_l : (List Int), EX prev_l : (List Int), EX used_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26))) ” &&
  “ (GraphBuildState g (0 : Int) next_l prev_l used_l_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_prefix : (List Int)) (prev_prefix : (List Int)) (used_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 26)) (PreH2 : (Pre g)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH8 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Int) (next_prefix)) = i)) (PreH12 : (((@Zlength Int) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l)) ,
  TT && emp 
|--
  “ (GraphBuildState g (0 : Int) next_prefix prev_prefix used_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_prefix) ((-1)))) ∧ (((@Znth Int) (k) (prev_prefix) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_prefix) ((-1)))) ∧ (((@Znth Int) (k) (next_prefix) ((-1)))  <  26))) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro g rows n next_prefix prev_prefix used_l i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have he:=encodes_empty next_prefix prev_prefix used_l (by omega) (by omega) H13
  have hg:GraphBuildState g 0 next_prefix prev_prefix used_l:=⟨H2,by rw[Zsublist_nil g 0 0 (by omega)];exact he⟩
  have hnb:=he.2.1.2
  have hpb:=he.2.2.1.2
  have hul:=he.2.2.2.1.1
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (GraphBuildState g (0 : Int) next_prefix prev_prefix used_l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_prefix) ((-1)))) ∧ (((@Znth Int) (k) (prev_prefix) ((-1)))  <  26))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_prefix) ((-1)))) ∧ (((@Znth Int) (k) (next_prefix) ((-1)))  <  26))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp3 : (((@Zlength Int) (used_l)) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z < n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  (charPtrArray2.full words n rows)
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l)
  ** (intArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX row_ptr : Int,
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < n) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1))) < 26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1))) < 26))) ” &&
  “ (GraphBuildState g z next_l_2 prev_l_2 used_l_2) ”
  &&  (charPtrArray2.missing_i words n z row_ptr rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (charArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (charArray.undef_full out 64)
  ** (intArray.full ( &( "next" ) ) 26 next_l_2)
  ** (intArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (intArray.full ( &( "used" ) ) 26 used_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (z < n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) < INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k < n)) ∧ ((0 : Int) <= q)) ∧ (q < ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  (charArray.full row_ptr ((@Zlength Int) ((Znth z rows __default))) (Znth z rows __default))
|--
  (charArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
)


theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro g rows n next_l prev_l used_l z row_ptr_2 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hr:=(H6 z ⟨H8,H1⟩).1.1.2
  have hd:=Znth_indep rows z __default [] (by omega)
  have hsp:
    (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full row_ptr_2 ((@Zlength Int) ((Znth z rows __default))) (Znth z rows __default))
    |-- (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full row_ptr_2 (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) := by
    rw[hd,hr,cstring_length]
    cancel
  intro heap hh
  exact hsp heap hh

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (row_ptr : Int) (z : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z  <  n)) (PreH9 : (((@Zlength Int) (next_l)) = 26)) (PreH10 : (((@Zlength Int) (prev_l)) = 26)) (PreH11 : (((@Zlength Int) (used_l)) = 26)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l)) ,
  (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z row_ptr rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z  <  n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1)  <  26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (WordScanState g z (0 : Int) next_l_2 prev_l_2 used_l_2 seen_l (-1)) ”
  &&  (naive_C_Rules.CharPtrArray2.missing_i words n z row_ptr rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full row_ptr (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH6 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH7 : ((0 : Int) <= z)) (PreH8 : (z  <  n)) (PreH9 : (((@Zlength Int) (next_l)) = 26)) (PreH10 : (((@Zlength Int) (prev_l)) = 26)) (PreH11 : (((@Zlength Int) (used_l)) = 26)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l)) ,
  TT && emp 
|--
  “ (WordScanState g z (0 : Int) next_l prev_l used_l ((@repeat_Z Int) ((0 : Int)) (26)) (-1)) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (26)))) = 26) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro g rows n next_l prev_l used_l z H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hws:=word_initial g z next_l prev_l used_l H14
  have hlen:=Zlength_nonneg (Znth z g [])
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (WordScanState g z (0 : Int) next_l prev_l used_l ((@repeat_Z Int) ((0 : Int)) (26)) (-1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (26)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : ((0 : Int) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z  <  n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last  <  26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l)
|--
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26) ” &&
  “ (last <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (z <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (last >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (z >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z  <  n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= last) ” &&
  “ (last  <  26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l)) = 26) ” &&
  “ (((@Zlength Int) (prev_l)) = 26) ” &&
  “ (((@Zlength Int) (used_l)) = 26) ” &&
  “ (((@Zlength Int) (seen_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26))) ” &&
  “ (WordScanState g z i next_l prev_l used_l seen_l last) ” &&
  “ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int)) ”
  &&  ((( &( "c" ) )) # Int |-> (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** ((( &( "words" ) )) # Ptr |-> (words))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "s" ) )) # Ptr |-> (saved_s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (z <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) <= INT_MAX)) (PreH6 : (last >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (z >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z  <  n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last  <  26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26) ” &&
  “ ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro g rows n next_l prev_l used_l seen_l z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  have hws:=H29
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H30
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_7_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int))  <  (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z  <  n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last  <  26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z  <  n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (WordScanState g z (i + 1) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int))  <  (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z  <  n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last  <  26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))  <  26))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_7_1 := by
  change canonical_solver_entail_wit_7_1
  unfold canonical_solver_entail_wit_7_1
  right
  intro g rows n next_l prev_l used_l seen_l z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35
  have hws:=H33
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H34
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hl:0 ≤ last ∧ last < 26:=by omega
  have he:=hws.2.1
  have hnd:=Znth_indep next_l last (-1) 0 (by rw[he.2.1.1];exact hl)
  have hpd:=Znth_indep prev_l x (-1) 0 (by rw[he.2.2.1.1];exact hx)
  have hnb:=he.2.1.2 last hl
  have hpb:=he.2.2.1.2 x hx
  have hedge:=edge_equiv_zero _ next_l prev_l used_l last x hws.2.1 hl hx
  have hf:=hedge.mpr (by dsimp only[x];omega)
  exact False.elim (by dsimp only[x] at hf;omega)

private noncomputable def canonical_solver_entail_wit_7_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z  <  n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last  <  26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z  <  n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (WordScanState g z (i + 1) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) = last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z  <  n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last  <  26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))  <  26))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_7_2 := by
  change canonical_solver_entail_wit_7_2
  unfold canonical_solver_entail_wit_7_2
  right
  intro g rows n next_l prev_l used_l seen_l z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36
  have hws:=H34
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H35
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hl:0 ≤ last ∧ last < 26:=by omega
  have he:=hws.2.1
  have hnd:=Znth_indep next_l last (-1) 0 (by rw[he.2.1.1];exact hl)
  have hpd:=Znth_indep prev_l x (-1) 0 (by rw[he.2.2.1.1];exact hx)
  have hnb:=he.2.1.2 last hl
  have hpb:=he.2.2.1.2 x hx
  have hnew:=word_updated_existing g z i last x next_l prev_l used_l seen_l hws ⟨hi.1,hread.1⟩ hl hx hchar (by dsimp only[x];omega) (by dsimp only[x];assumption)
  have hnextb:=hnew.2.1.2.1.2
  have hprevb:=hnew.2.1.2.2.1.2
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))  <  26))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))  <  26))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp3 : (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp4 : (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp5 : (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp7 : ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_7_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z  <  n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last  <  26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z  <  n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (WordScanState g z (i + 1) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z  <  n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last  <  26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))  <  26))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_7_3 := by
  change canonical_solver_entail_wit_7_3
  unfold canonical_solver_entail_wit_7_3
  right
  intro g rows n next_l prev_l used_l seen_l z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35
  have hws:=H33
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H34
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hl:0 ≤ last ∧ last < 26:=by omega
  have he:=hws.2.1
  have hnd:=Znth_indep next_l last (-1) 0 (by rw[he.2.1.1];exact hl)
  have hpd:=Znth_indep prev_l x (-1) 0 (by rw[he.2.2.1.1];exact hx)
  have hnb:=he.2.1.2 last hl
  have hpb:=he.2.2.1.2 x hx
  have hedge:=edge_equiv_zero _ next_l prev_l used_l last x hws.2.1 hl hx
  have hf:=hedge.mp (by dsimp only[x];omega)
  exact False.elim (by dsimp only[x] at hf;omega)

private noncomputable def canonical_solver_entail_wit_7_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int))  <  (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z  <  n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last  <  26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z  <  n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (WordScanState g z (i + 1) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth last next_l (0 : Int))  <  (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z  <  n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last  <  26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))  <  26))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_7_4 := by
  change canonical_solver_entail_wit_7_4
  unfold canonical_solver_entail_wit_7_4
  right
  intro g rows n next_l prev_l used_l seen_l z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hws:=H32
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H33
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hl:0 ≤ last ∧ last < 26:=by omega
  have he:=hws.2.1
  have hnd:=Znth_indep next_l last (-1) 0 (by rw[he.2.1.1];exact hl)
  have hpd:=Znth_indep prev_l x (-1) 0 (by rw[he.2.2.1.1];exact hx)
  have hnb:=he.2.1.2 last hl
  have hpb:=he.2.2.1.2 x hx
  have hneg:Znth x prev_l 0 < 0:=by dsimp only[x];assumption
  have hnew:=word_step_new g z i last x next_l prev_l used_l seen_l hz ⟨hi.1,hread.1⟩ hl hx hws hchar (by omega) (by omega) (by dsimp only[x];assumption)
  have hnextb:=hnew.2.1.2.1.2
  have hprevb:=hnew.2.1.2.2.1.2
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (WordScanState g z (i + 1) ((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l))) ((-1)))  <  26))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))) ∧ (((@Znth Int) (k) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l))) ((-1)))  <  26))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp3 : (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp4 : (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp5 : (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (last) (prev_l)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength Int) (((@replace_Znth Int) (last) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (next_l)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp7 : ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_7_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last  <  (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z  <  n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last  <  26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z  <  n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ” &&
  “ ((-1) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (WordScanState g z (i + 1) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ”
  &&  (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (last  <  (0 : Int))) (PreH2 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH3 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (List Int)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (List Int)) (rows)) = n)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z  <  n)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last  <  26)) (PreH23 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH24 : (((@Zlength Int) (next_l)) = 26)) (PreH25 : (((@Zlength Int) (prev_l)) = 26)) (PreH26 : (((@Zlength Int) (used_l)) = 26)) (PreH27 : (((@Zlength Int) (seen_l)) = 26)) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH31 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH32 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (WordScanState g z (i + 1) next_l prev_l ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) ” &&
  “ ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_7_5 := by
  change canonical_solver_entail_wit_7_5
  unfold canonical_solver_entail_wit_7_5
  right
  intro g rows n next_l prev_l used_l seen_l z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  have hws:=H30
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H31
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hnew:=word_step_first g z i last x next_l prev_l used_l seen_l hz ⟨hi.1,hread.1⟩ hx hws hchar (by omega)
  have hnextb:=hnew.2.1.2.1.2
  have hprevb:=hnew.2.1.2.2.1.2
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (WordScanState g z (i + 1) next_l prev_l ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)) ((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)) ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (seen_l)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) (((@replace_Znth Int) (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)) (1) (used_l)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp3 : ((i + 1) <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int)))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z  <  n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last  <  26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) = (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX seen_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX))) ” &&
  “ forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z  <  n) ” &&
  “ ((-1) <= last) ” &&
  “ (last  <  26) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (seen_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (GraphBuildState g (z + 1) next_l_2 prev_l_2 used_l_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "seen" ) ) 26 seen_l_2)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH6 : ((0 : Int) <= z)) (PreH7 : (z  <  n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last  <  26)) (PreH12 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (seen_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH20 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) = (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
|--
  “ (GraphBuildState g (z + 1) next_l prev_l used_l) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro g rows n words next_l prev_l used_l seen_l saved_s z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hws:=H19
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hnew:=word_finish g z i last next_l prev_l used_l seen_l hz hi hws (by assumption)
  have hr:=(H5 z (by omega)).1.1.2
  have hsp:
    (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
    |-- (naive_C_Rules.CharPtrArray2.full words n rows) := by
    sep_apply (restore_row words n z saved_s rows (Znth z g []) (by omega) hr)
    cancel
  have hp0 : (GraphBuildState g (z + 1) next_l prev_l used_l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l : (List Int), EX output_l : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 26) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 26) ” &&
  “ (((@Zlength Int) (output_l)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (0 : Int) visited_l output_l) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) (0 : Int) output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out (0 : Int) 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (z : Int) ,
forall (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH7 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH8 : ((0 : Int) <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Int) (next_l)) = 26)) (PreH11 : (((@Zlength Int) (prev_l)) = 26)) (PreH12 : (((@Zlength Int) (used_l)) = 26)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l)) ,
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (0 : Int) ((@repeat_Z Int) ((0 : Int)) (26)) (@List.nil Int)) ” &&
  “ (GraphBuildState g n next_l prev_l used_l) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (26)))) = 26) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  right
  intro g rows n next_l prev_l used_l z H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have htrav:=traversal_zero next_l prev_l used_l (List.replicate 26 0) zero_state.1 zero_state.2
  have hg:GraphBuildState g n next_l prev_l used_l:=by convert H15 using 1 <;> omega
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (TraversalState next_l prev_l used_l (0 : Int) ((@repeat_Z Int) ((0 : Int)) (26)) (@List.nil Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : (GraphBuildState g n next_l prev_l used_l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (26)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp3 : (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start  <  26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start  <  26) ” &&
  “ ((-1) <= start) ” &&
  “ (start  <  26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (PathScanState next_l_2 prev_l_2 used_l_2 start start visited_l_2 output_l_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start  <  26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  TT && emp 
|--
  “ (PathScanState next_l prev_l used_l start start visited_l output_l) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_11 := by
  change canonical_solver_entail_wit_11
  unfold canonical_solver_entail_wit_11
  right
  intro g rows n next_l prev_l used_l visited_l output_l start len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hpath:=path_start _ next_l prev_l used_l visited_l output_l start H19.2 H20 ⟨H8,H3⟩ H2 H1
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (PathScanState next_l prev_l used_l start start visited_l output_l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start  <  26)) (PreH9 : ((-1) <= c)) (PreH10 : (c  <  26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) (len + 1) (output_l ++ ((97 + c) :: (@List.nil Int))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out (len + 1) 64)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 ((@replace_Znth Int) (c) (1) (visited_l)))
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start  <  26) ” &&
  “ ((-1) <= (Znth c next_l (0 : Int))) ” &&
  “ ((Znth c next_l (0 : Int))  <  26) ” &&
  “ ((0 : Int) <= (len + 1)) ” &&
  “ ((len + 1) <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = (len + 1)) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (PathScanState next_l_2 prev_l_2 used_l_2 start (Znth c next_l (0 : Int)) visited_l_2 output_l_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) (len + 1) output_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out (len + 1) 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start  <  26)) (PreH9 : ((-1) <= c)) (PreH10 : (c  <  26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  TT && emp 
|--
  “ (PathScanState next_l prev_l used_l start (Znth c next_l (0 : Int)) ((@replace_Znth Int) (c) (1) (visited_l)) (output_l ++ ((97 + c) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (c) (1) (visited_l)))) = 26) ” &&
  “ (((@Zlength Int) ((output_l ++ ((97 + c) :: (@List.nil Int))))) = (len + 1)) ” &&
  “ ((len + 1) <= 26) ” &&
  “ ((Znth c next_l (0 : Int))  <  26) ” &&
  “ ((-1) <= (Znth c next_l (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_12 := by
  change canonical_solver_entail_wit_12
  unfold canonical_solver_entail_wit_12
  right
  intro g rows n next_l prev_l used_l visited_l output_l start c len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hnew:=path_extend _ next_l prev_l used_l visited_l output_l start c H20.2 H21 ⟨H2,H10⟩
  have hm:=path_scan_output _ next_l prev_l used_l _ _ start _ H20.2 hnew
  have hlen:=output_length_bound _ hm.1 (fun c hc=>path_output_bounds _ _ _ _ _ _ _ c hnew hc)
  simp only[Zlength_app,Zlength_cons,Zlength_nil] at hlen
  have hnb:=defaults_bounded next_l c H20.2.2.1 ⟨H2,H10⟩
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (PathScanState next_l prev_l used_l start (Znth c next_l (0 : Int)) ((@replace_Znth Int) (c) (1) (visited_l)) (output_l ++ ((97 + c) :: (@List.nil Int)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) (((@replace_Znth Int) (c) (1) (visited_l)))) = 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) ((output_l ++ ((97 + c) :: (@List.nil Int))))) = (len + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp3 : ((len + 1) <= 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp4 : ((Znth c next_l (0 : Int))  <  26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp5 : ((-1) <= (Znth c next_l (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_13_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (c  <  (0 : Int))) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start  <  26)) (PreH8 : ((-1) <= c)) (PreH9 : (c  <  26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start  <  26) ” &&
  “ ((-1) <= c) ” &&
  “ (c  <  26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1) visited_l_2 output_l_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (c  <  (0 : Int))) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start  <  26)) (PreH8 : ((-1) <= c)) (PreH9 : (c  <  26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1) visited_l output_l) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_13_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_13_1 := by
  change canonical_solver_entail_wit_13_1
  unfold canonical_solver_entail_wit_13_1
  right
  intro g rows n next_l prev_l used_l visited_l output_l start c len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hpath:PathScanState next_l prev_l used_l start (-1) visited_l output_l:=by convert H20 using 1 <;> omega
  have ht:=path_finish _ next_l prev_l used_l visited_l output_l start H19.2 hpath
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (TraversalState next_l prev_l used_l (start + 1) visited_l output_l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_13_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start  <  26)) (PreH9 : ((-1) <= c)) (PreH10 : (c  <  26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l)
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= start) ” &&
  “ (start  <  26) ” &&
  “ ((-1) <= c) ” &&
  “ (c  <  26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1) visited_l_2 output_l_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : (c >= (0 : Int))) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start  <  26)) (PreH9 : ((-1) <= c)) (PreH10 : (c  <  26)) (PreH11 : ((0 : Int) <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Int) (output_l)) = len)) (PreH14 : (((@Zlength Int) (next_l)) = 26)) (PreH15 : (((@Zlength Int) (prev_l)) = 26)) (PreH16 : (((@Zlength Int) (used_l)) = 26)) (PreH17 : (((@Zlength Int) (visited_l)) = 26)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l)) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l)) ,
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1) visited_l output_l) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_13_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_13_2 := by
  change canonical_solver_entail_wit_13_2
  unfold canonical_solver_entail_wit_13_2
  right
  intro g rows n next_l prev_l used_l visited_l output_l start c len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  obtain ⟨vb,ob,path,ht,hh,hp,hm,ho,hc⟩:=H21
  have hf:False:=by rcases hc with he|⟨hb,hz⟩ <;> omega
  exact False.elim hf

private noncomputable def canonical_solver_entail_wit_14_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= start)) (PreH6 : (start  <  26)) (PreH7 : ((-1) <= c)) (PreH8 : (c  <  26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l)) (PreH17 : (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (start + 1)) ” &&
  “ ((start + 1) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1) visited_l_2 output_l_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (c : Int) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= start)) (PreH6 : (start  <  26)) (PreH7 : ((-1) <= c)) (PreH8 : (c  <  26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l)) (PreH17 : (TraversalState next_l prev_l used_l (start + 1) visited_l output_l)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_14_1 := by
  change canonical_solver_entail_wit_14_1
  unfold canonical_solver_entail_wit_14_1
  right
  intro g rows n next_l prev_l used_l visited_l output_l start c len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hnb:=H16.2.2.1.2
  have hpb:=H16.2.2.2.1.2
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_14_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start used_l (0 : Int)) = (0 : Int))) (PreH2 : (start  <  26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (start + 1)) ” &&
  “ ((start + 1) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1) visited_l_2 output_l_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start used_l (0 : Int)) = (0 : Int))) (PreH2 : (start  <  26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= start)) (PreH8 : (start <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1) visited_l output_l) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_14_2 := by
  change canonical_solver_entail_wit_14_2
  unfold canonical_solver_entail_wit_14_2
  right
  intro g rows n next_l prev_l used_l visited_l output_l start len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have ht:=traversal_skip next_l prev_l used_l visited_l output_l start H19 ⟨H7,H2⟩ (by intro hh;have hv:=hh.2.1;omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (TraversalState next_l prev_l used_l (start + 1) visited_l output_l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_14_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start  <  26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (start + 1)) ” &&
  “ ((start + 1) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1) visited_l_2 output_l_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : ((Znth start prev_l (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth start used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (start  <  26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= start)) (PreH9 : (start <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1) visited_l output_l) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_14_3 := by
  change canonical_solver_entail_wit_14_3
  unfold canonical_solver_entail_wit_14_3
  right
  intro g rows n next_l prev_l used_l visited_l output_l start len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hd:=Znth_indep prev_l start (-1) 0 (by rw[H14];exact ⟨H8,H3⟩)
  have ht:=traversal_skip next_l prev_l used_l visited_l output_l start H20 ⟨H8,H3⟩ (by intro hh;have hv:=hh.2.2;omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (TraversalState next_l prev_l used_l (start + 1) visited_l output_l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_15 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 26 visited_l_2 output_l_2) ” &&
  “ (CoverageScanState used_l_2 visited_l_2 (0 : Int)) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (start : Int) (len : Int) ,
forall (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= start)) (PreH7 : (start <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l)) ,
  TT && emp 
|--
  “ (CoverageScanState used_l visited_l (0 : Int)) ” &&
  “ (TraversalState next_l prev_l used_l 26 visited_l output_l) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_15 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_15 := by
  change canonical_solver_entail_wit_15
  unfold canonical_solver_entail_wit_15
  right
  intro g rows n next_l prev_l used_l visited_l output_l start len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have ht:TraversalState next_l prev_l used_l 26 visited_l output_l:=by convert H18 using 1 <;> omega
  have hc:CoverageScanState used_l visited_l 0:=⟨H17.2.2.2.2.1,ht.1.1,by intro c hc;omega⟩
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (CoverageScanState used_l visited_l (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : (TraversalState next_l prev_l used_l 26 visited_l output_l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_16 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : (c >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH19 : (CoverageScanState used_l visited_l c)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (SuccessfulTraversal g next_l_2 prev_l_2 used_l_2 visited_l_2 output_l_2) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : (c >= 26)) (PreH2 : (n = ((@Zlength (List Int)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (List Int)) (rows)) = n)) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= 26)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Int) (output_l)) = len)) (PreH11 : (((@Zlength Int) (next_l)) = 26)) (PreH12 : (((@Zlength Int) (prev_l)) = 26)) (PreH13 : (((@Zlength Int) (used_l)) = 26)) (PreH14 : (((@Zlength Int) (visited_l)) = 26)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l)) (PreH18 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH19 : (CoverageScanState used_l visited_l c)) ,
  TT && emp 
|--
  “ (SuccessfulTraversal g next_l prev_l used_l visited_l output_l) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_16 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_16 := by
  change canonical_solver_entail_wit_16
  unfold canonical_solver_entail_wit_16
  right
  intro g rows n next_l prev_l used_l visited_l output_l c len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have he:=graph_complete g n next_l prev_l used_l H2 H17
  have hc:CoverageScanState used_l visited_l 26:=by convert H19 using 1 <;> omega
  have hg:=successful_restoration g next_l prev_l used_l visited_l output_l H17.1 he H18 hc
  have hs:SuccessfulTraversal g next_l prev_l used_l visited_l output_l:=⟨he,H18,hc,hg⟩
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_17_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c used_l (0 : Int)) = (0 : Int))) (PreH2 : (c  <  26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH20 : (CoverageScanState used_l visited_l c)) ,
  (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 26 visited_l_2 output_l_2) ” &&
  “ (CoverageScanState used_l_2 visited_l_2 (c + 1)) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c used_l (0 : Int)) = (0 : Int))) (PreH2 : (c  <  26)) (PreH3 : (n = ((@Zlength (List Int)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (List Int)) (rows)) = n)) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= 26)) (PreH9 : ((0 : Int) <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Int) (output_l)) = len)) (PreH12 : (((@Zlength Int) (next_l)) = 26)) (PreH13 : (((@Zlength Int) (prev_l)) = 26)) (PreH14 : (((@Zlength Int) (used_l)) = 26)) (PreH15 : (((@Zlength Int) (visited_l)) = 26)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l)) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH20 : (CoverageScanState used_l visited_l c)) ,
  TT && emp 
|--
  “ (CoverageScanState used_l visited_l (c + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_17_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_17_1 := by
  change canonical_solver_entail_wit_17_1
  unfold canonical_solver_entail_wit_17_1
  right
  intro g rows n next_l prev_l used_l visited_l output_l c len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hc:=coverage_step used_l visited_l c H20 (by omega) (Or.inl H1)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (CoverageScanState used_l visited_l (c + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_17_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c  <  26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l)
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX next_l_2 : (List Int), EX prev_l_2 : (List Int), EX used_l_2 : (List Int), EX visited_l_2 : (List Int), EX output_l_2 : (List Int),
  “ (n = ((@Zlength (List Int)) (g))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength (List Int)) (rows)) = n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= 26) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= 26) ” &&
  “ (((@Zlength Int) (output_l_2)) = len) ” &&
  “ (((@Zlength Int) (next_l_2)) = 26) ” &&
  “ (((@Zlength Int) (prev_l_2)) = 26) ” &&
  “ (((@Zlength Int) (used_l_2)) = 26) ” &&
  “ (((@Zlength Int) (visited_l_2)) = 26) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l_2) ((-1)))) ∧ (((@Znth Int) (k) (next_l_2) ((-1)))  <  26))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l_2) ((-1)))) ∧ (((@Znth Int) (k) (prev_l_2) ((-1)))  <  26))) ” &&
  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2) ” &&
  “ (TraversalState next_l_2 prev_l_2 used_l_2 26 visited_l_2 output_l_2) ” &&
  “ (CoverageScanState used_l_2 visited_l_2 (c + 1)) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (naive_C_Rules.IntArray.full ( &( "next" ) ) 26 next_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "prev" ) ) 26 prev_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "used" ) ) 26 used_l_2)
  ** (naive_C_Rules.IntArray.full ( &( "visited" ) ) 26 visited_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l_2)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c  <  26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  TT && emp 
|--
  “ (CoverageScanState used_l visited_l (c + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_17_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_entail_wit_17_2 := by
  change canonical_solver_entail_wit_17_2
  unfold canonical_solver_entail_wit_17_2
  right
  intro g rows n next_l prev_l used_l visited_l output_l c len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hc:=coverage_step used_l visited_l c H21 (by omega) (Or.inr H1)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (CoverageScanState used_l visited_l (c + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Int) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l)) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) (len + 1) (output_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out (len + 1) 64)
  ** (naive_C_Rules.CharPtrArray2.full words n rows)
|--
  EX result : (List Int),
  “ (1 = 1) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g ((@Option.some (List Int)) (result))) ” &&
  “ (((@Zlength Int) (result))  <  64) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out (((@Zlength Int) (result)) + 1) (result ++ ((0 : Int) :: (@List.nil Int))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out (((@Zlength Int) (result)) + 1) 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (len : Int) ,
forall (PreH1 : (n = ((@Zlength (List Int)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (List Int)) (rows)) = n)) (PreH5 : ((0 : Int) <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Int) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l)) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) (len + 1) (output_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out (len + 1) 64)
|--
  EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g ((@Option.some (List Int)) (result))) ” &&
  “ (((@Zlength Int) (result))  <  64) ”
  &&  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out (((@Zlength Int) (result)) + 1) (result ++ ((0 : Int) :: (@List.nil Int))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out (((@Zlength Int) (result)) + 1) 64)
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro g rows n out next_l prev_l used_l visited_l output_l len H1 H2 H3 H4 H5 H6 H7 H8
  have hs:Spec g (some output_l):=H8.2.2.2
  have hsp:
    (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) (len + 1) (output_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out (len + 1) 64)
    |-- (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out (((@Zlength Int) ((output_l))) + 1) ((output_l) ++ ((0 : Int) :: (@List.nil Int))))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out (((@Zlength Int) ((output_l))) + 1) 64) := by
    simp only[H7]
    sep_apply (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg_to_full out 0 (len+1) (output_l++[0]))
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g ((@Option.some (List Int)) ((output_l)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) ((output_l)))  <  64) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨output_l,hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c  <  26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX written : Int, EX «partial» : (List Int),
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= written) ” &&
  “ (written <= 26) ” &&
  “ (((@Zlength Int) («partial»)) = written) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out written «partial»)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out written 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (visited_l : (List Int)) (output_l : (List Int)) (c : Int) (len : Int) ,
forall (PreH1 : ((Znth c visited_l (0 : Int)) = (0 : Int))) (PreH2 : ((Znth c used_l (0 : Int)) ≠ (0 : Int))) (PreH3 : (c  <  26)) (PreH4 : (n = ((@Zlength (List Int)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (List Int)) (rows)) = n)) (PreH8 : ((0 : Int) <= c)) (PreH9 : (c <= 26)) (PreH10 : ((0 : Int) <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Int) (output_l)) = len)) (PreH13 : (((@Zlength Int) (next_l)) = 26)) (PreH14 : (((@Zlength Int) (prev_l)) = 26)) (PreH15 : (((@Zlength Int) (used_l)) = 26)) (PreH16 : (((@Zlength Int) (visited_l)) = 26)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l)) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l)) (PreH21 : (CoverageScanState used_l visited_l c)) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
|--
  EX «partial» : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= ((@Zlength Int) («partial»))) ” &&
  “ (((@Zlength Int) («partial»)) <= 26) ”
  &&  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out ((@Zlength Int) («partial»)) «partial»)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out ((@Zlength Int) («partial»)) 64)
)

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  right
  intro g rows n out next_l prev_l used_l visited_l output_l c len H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have he:=graph_complete g n next_l prev_l used_l H4 H19
  have hs:=unvisited_impossible g next_l prev_l used_l visited_l output_l c he H20 (by omega) H2 H1
  have hsp:
    (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.seg out (0 : Int) len output_l)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out len 64)
    |-- (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out ((@Zlength Int) ((output_l))) (output_l))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out ((@Zlength Int) ((output_l))) 64) := by
    simp only[H12]
    cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= ((@Zlength Int) ((output_l)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) ((output_l))) <= 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨output_l,hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth last next_l (0 : Int)) ≠ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z  <  n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last  <  26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX written : Int, EX «partial» : (List Int),
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= written) ” &&
  “ (written <= 26) ” &&
  “ (((@Zlength Int) («partial»)) = written) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out written «partial»)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out written 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth last next_l (0 : Int)) ≠ ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH3 : (last >= (0 : Int))) (PreH4 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH5 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (List Int)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (List Int)) (rows)) = n)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z  <  n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last  <  26)) (PreH25 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH26 : (((@Zlength Int) (next_l)) = 26)) (PreH27 : (((@Zlength Int) (prev_l)) = 26)) (PreH28 : (((@Zlength Int) (used_l)) = 26)) (PreH29 : (((@Zlength Int) (seen_l)) = 26)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH33 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH34 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX «partial» : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= ((@Zlength Int) («partial»))) ” &&
  “ (((@Zlength Int) («partial»)) <= 26) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out ((@Zlength Int) («partial»)) «partial»)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out ((@Zlength Int) («partial»)) 64)
)

theorem proof_of_solver_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_return_wit_3 := by
  change canonical_solver_return_wit_3
  unfold canonical_solver_return_wit_3
  right
  intro g rows n words out next_l prev_l used_l seen_l saved_s z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hws:=H32
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H33
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hs:=outgoing_impossible g z i last x next_l prev_l used_l seen_l hws hz ⟨hi.1,hread.1⟩ (by omega) hx hchar (by omega) (by dsimp only[x];assumption)
  have hr:=(H18 z (by omega)).1.1.2
  have hsp:
    (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
    |-- (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out ((@Zlength Int) ((([]:List Int)))) (([]:List Int)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out ((@Zlength Int) ((([]:List Int)))) 64) := by
    simp only[Zlength_nil]
    sep_apply (restore_row words n z saved_s rows (Znth z g []) (by omega) hr)
    sep_apply (empty_output out)
    first | exact fun _ h=>h | cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= ((@Zlength Int) ((([]:List Int))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) ((([]:List Int)))) <= 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨([]:List Int),hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) ≠ last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int))  <  (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z  <  n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last  <  26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX written : Int, EX «partial» : (List Int),
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= written) ” &&
  “ (written <= 26) ” &&
  “ (((@Zlength Int) («partial»)) = written) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out written «partial»)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out written 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) ≠ last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int))  <  (0 : Int))) (PreH4 : (last >= (0 : Int))) (PreH5 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH6 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (List Int)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (List Int)) (rows)) = n)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH20 : ((0 : Int) <= z)) (PreH21 : (z  <  n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last  <  26)) (PreH26 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH27 : (((@Zlength Int) (next_l)) = 26)) (PreH28 : (((@Zlength Int) (prev_l)) = 26)) (PreH29 : (((@Zlength Int) (used_l)) = 26)) (PreH30 : (((@Zlength Int) (seen_l)) = 26)) (PreH31 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH34 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH35 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX «partial» : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= ((@Zlength Int) («partial»))) ” &&
  “ (((@Zlength Int) («partial»)) <= 26) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out ((@Zlength Int) («partial»)) «partial»)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out ((@Zlength Int) («partial»)) 64)
)

theorem proof_of_solver_return_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_return_wit_4 := by
  change canonical_solver_return_wit_4
  unfold canonical_solver_return_wit_4
  right
  intro g rows n words out next_l prev_l used_l seen_l saved_s z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hws:=H33
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H34
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hs:=incoming_impossible g z i last x next_l prev_l used_l seen_l hws hz ⟨hi.1,hread.1⟩ (by omega) hx hchar (by dsimp only[x];omega) (by dsimp only[x];assumption)
  have hr:=(H19 z (by omega)).1.1.2
  have hsp:
    (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
    |-- (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out ((@Zlength Int) ((([]:List Int)))) (([]:List Int)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out ((@Zlength Int) ((([]:List Int)))) 64) := by
    simp only[Zlength_nil]
    sep_apply (restore_row words n z saved_s rows (Znth z g []) (by omega) hr)
    sep_apply (empty_output out)
    first | exact fun _ h=>h | cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= ((@Zlength Int) ((([]:List Int))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) ((([]:List Int)))) <= 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨([]:List Int),hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) ≠ last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z  <  n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last  <  26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX written : Int, EX «partial» : (List Int),
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= written) ” &&
  “ (written <= 26) ” &&
  “ (((@Zlength Int) («partial»)) = written) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out written «partial»)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out written 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) ≠ last)) (PreH2 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) prev_l (0 : Int)) >= (0 : Int))) (PreH3 : ((Znth last next_l (0 : Int)) = ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH4 : ((Znth last next_l (0 : Int)) >= (0 : Int))) (PreH5 : (last >= (0 : Int))) (PreH6 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH7 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (List Int)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (List Int)) (rows)) = n)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH21 : ((0 : Int) <= z)) (PreH22 : (z  <  n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last  <  26)) (PreH27 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH28 : (((@Zlength Int) (next_l)) = 26)) (PreH29 : (((@Zlength Int) (prev_l)) = 26)) (PreH30 : (((@Zlength Int) (used_l)) = 26)) (PreH31 : (((@Zlength Int) (seen_l)) = 26)) (PreH32 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH35 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH36 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) = (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX «partial» : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= ((@Zlength Int) («partial»))) ” &&
  “ (((@Zlength Int) («partial»)) <= 26) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out ((@Zlength Int) («partial»)) «partial»)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out ((@Zlength Int) («partial»)) 64)
)

theorem proof_of_solver_return_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_return_wit_5 := by
  change canonical_solver_return_wit_5
  unfold canonical_solver_return_wit_5
  right
  intro g rows n words out next_l prev_l used_l seen_l saved_s z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hws:=H34
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H35
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hs:=incoming_impossible g z i last x next_l prev_l used_l seen_l hws hz ⟨hi.1,hread.1⟩ (by omega) hx hchar (by dsimp only[x];omega) (by dsimp only[x];assumption)
  have hr:=(H20 z (by omega)).1.1.2
  have hsp:
    (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
    |-- (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out ((@Zlength Int) ((([]:List Int)))) (([]:List Int)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out ((@Zlength Int) ((([]:List Int)))) 64) := by
    simp only[Zlength_nil]
    sep_apply (restore_row words n z saved_s rows (Znth z g []) (by omega) hr)
    sep_apply (empty_output out)
    first | exact fun _ h=>h | cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= ((@Zlength Int) ((([]:List Int))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) ((([]:List Int)))) <= 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨([]:List Int),hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z  <  n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last  <  26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH31 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) ≠ (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX written : Int, EX «partial» : (List Int),
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= written) ” &&
  “ (written <= 26) ” &&
  “ (((@Zlength Int) («partial»)) = written) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out written «partial»)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out written 64)
) ∨
(
forall (g : (List (List Int))) (rows : (List (List Int))) (n : Int) (words : Int) (out : Int) (next_l : (List Int)) (prev_l : (List Int)) (used_l : (List Int)) (seen_l : (List Int)) (saved_s : Int) (z : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97))) (PreH2 : (((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97)  <  26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (List Int)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (List Int)) (rows)) = n)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  n)) -> ((((((0 : Int)  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))) <= 100000)) ∧ (((@Znth (List Int)) (k) (rows) ((@List.nil Int))) = ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) ∧ ( SimpleC.stdlib.string_lib.valid_string  ((@Znth (List Int)) (k) (g) ((@List.nil Int))))) ∧ (( SimpleC.stdlib.string_lib.string_length  (((@Znth (List Int)) (k) (g) ((@List.nil Int)))))  <  INT_MAX)))) (PreH16 : ((0 : Int) <= z)) (PreH17 : (z  <  n)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last  <  26)) (PreH22 : forall (k : Int), forall (q : Int), ((((((0 : Int) <= k) ∧ (k  <  n)) ∧ ((0 : Int) <= q)) ∧ (q  <  ((@Zlength Int) (((@Znth (List Int)) (k) (g) ((@List.nil Int))))))) -> ((97 <= ((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int)))) ∧ (((@Znth Int) (q) (((@Znth (List Int)) (k) (g) ((@List.nil Int)))) ((0 : Int))) <= 122)))) (PreH23 : (((@Zlength Int) (next_l)) = 26)) (PreH24 : (((@Zlength Int) (prev_l)) = 26)) (PreH25 : (((@Zlength Int) (used_l)) = 26)) (PreH26 : (((@Zlength Int) (seen_l)) = 26)) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (next_l) ((-1)))) ∧ (((@Znth Int) (k) (next_l) ((-1)))  <  26)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k  <  26)) -> (((-1) <= ((@Znth Int) (k) (prev_l) ((-1)))) ∧ (((@Znth Int) (k) (prev_l) ((-1)))  <  26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last)) (PreH30 : ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) ≠ (0 : Int))) (PreH31 : ((Znth ((Znth i ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) (0 : Int)) - 97) seen_l (0 : Int)) ≠ (0 : Int))) ,
  (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
|--
  EX «partial» : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) ” &&
  “ ((0 : Int) <= ((@Zlength Int) («partial»))) ” &&
  “ (((@Zlength Int) («partial»)) <= 26) ”
  &&  (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out ((@Zlength Int) («partial»)) «partial»)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out ((@Zlength Int) («partial»)) 64)
)

theorem proof_of_solver_return_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_goal.solver_return_wit_6 := by
  change canonical_solver_return_wit_6
  unfold canonical_solver_return_wit_6
  right
  intro g rows n words out next_l prev_l used_l seen_l saved_s z i last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hws:=H29
  have hz:0 ≤ z ∧ z < Zlength g:=by omega
  have hi:0 ≤ i ∧ i ≤ Zlength (Znth z g []):=by omega
  have hread:=cstring_nonzero (Znth z g []) i hi H30
  let x:Int:=Znth i (Str.c_string (Znth z g [])) 0-97
  have hxdef:x=Znth i (Str.c_string (Znth z g [])) 0-97:=rfl
  have hchar:Znth i (Znth z g []) 0=97+x:=by omega
  have hwb:=forall_mem hws.1.2 _ (SumLib.Znth_In_Zlength g [] z hz)
  have hletters:=forall_mem hwb.2 _ (SumLib.Znth_In_Zlength (Znth z g []) 0 i ⟨hi.1,hread.1⟩)
  change 97 ≤ Znth i (Znth z g []) 0 ∧ Znth i (Znth z g []) 0 ≤ 122 at hletters
  have hx:0 ≤ x ∧ x < 26:=by omega
  have hs:=duplicate_impossible g z i last x next_l prev_l used_l seen_l hws hz ⟨hi.1,hread.1⟩ hx hchar (by dsimp only[x];assumption)
  have hr:=(H15 z (by omega)).1.1.2
  have hsp:
    (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full saved_s (((@Zlength Int) (((@Znth (List Int)) (z) (g) ((@List.nil Int))))) + 1) ( SimpleC.stdlib.string_lib.c_string  (((@Znth (List Int)) (z) (g) ((@List.nil Int))))))
  ** (naive_C_Rules.CharPtrArray2.missing_i words n z saved_s rows)
  ** (((words + (z * sizeof(PTR)))) # Ptr |-> (saved_s))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_full out 64)
    |-- (naive_C_Rules.CharPtrArray2.full words n rows)
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.full out ((@Zlength Int) ((([]:List Int)))) (([]:List Int)))
  ** (({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray.undef_seg out ((@Zlength Int) ((([]:List Int)))) 64) := by
    simp only[Zlength_nil]
    sep_apply (restore_row words n z saved_s rows (Znth z g []) (by omega) hr)
    sep_apply (empty_output out)
    first | exact fun _ h=>h | cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.Spec  g (@Option.none (List Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= ((@Zlength Int) ((([]:List Int))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) ((([]:List Int)))) <= 26) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨([]:List Int),hp0,hp1,hp2,hsp heap hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_proof_manual
