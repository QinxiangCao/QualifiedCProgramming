import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



set_option maxHeartbeats 800000
set_option maxErrors 1000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem empty_int_seg (p i : Int) : naive_C_Rules.IntArray.seg p i i []=emp := by
  funext heap
  apply propext
  have h:=naive_C_Rules.IntArray.seg_empty p i i
  exact ⟨fun hh=>(h.1 heap hh).2,fun hh=>h.2 heap ⟨rfl,hh⟩⟩

theorem empty_undef_seg (p i : Int) : naive_C_Rules.IntArray.undef_seg p i i=emp := by
  funext heap
  exact propext ⟨naive_C_Rules.IntArray.undef_seg_empty p i |>.1 heap,naive_C_Rules.IntArray.undef_seg_empty p i |>.2 heap⟩

theorem int_single_zero (p v : Int) : naive_C_Rules.store_int p v |-- naive_C_Rules.IntArray.seg p 0 1 [v] := by
  have h:=naive_C_Rules.IntArray.seg_single p 0 v
  change naive_C_Rules.store_int (p+0*4) v |-- naive_C_Rules.IntArray.seg p 0 1 [v] at h
  simpa only[Int.zero_mul,Int.add_zero] using h
private theorem shape_values (x n : Int) :
    naive_C_Rules.IntArray.full_shape x n |-- EX L : List Int,naive_C_Rules.IntArray.full x n L := by
  sep_apply (naive_C_Rules.IntArray.full_shape_to_full x n)
  Intros values
  Exists values
  cancel

private noncomputable def canonical_bfs_safety_wit_18 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int)  <  l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v  <  nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far  <  nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e  <  ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (naive_C_Rules.IntArray.full dist nv dist_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data)
|--
  “ (((Znth v dist_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth v dist_data (0 : Int)) + 1)) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int)  <  l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v  <  nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far  <  nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e  <  ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (naive_C_Rules.IntArray.full dist nv dist_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "parent" ) )) # Ptr |-> (parent))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "src" ) )) # Int |-> (src))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "far" ) )) # Int |-> (far))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** ((( &( "q" ) )) # Ptr |-> (q))
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data)
|--
  “ (((Znth v dist_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth v dist_data (0 : Int)) + 1)) ”
)

theorem proof_of_bfs_safety_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.bfs_safety_wit_18 := by
  change canonical_bfs_safety_wit_18
  unfold canonical_bfs_safety_wit_18
  right
  intro nv edges head_p to_p next_p head_data to_data next_data src parent dist queue_data parent_data dist_data l r v far e q H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hq:=H19.1
  have he:=hq.2.2.2.2.2.2.2.2.2.1 (l-1) (by omega)
  rw[← H19.2.2.1] at he
  have hd:=hq.2.2.2.2.2.2.2.2.2.2.2.2.2 v ⟨H11,H12⟩ he.2
  have hb:=graph_distance_bounds nv (src+1) (v+1) _ edges H5.1 (by have h:=hq.2.2.2.2.2.2.1;omega) hd
  rw[Znth_indep dist_data v (-1) 0 (by rw[hq.2.1];exact ⟨H11,H12⟩)] at hb
  have hp0 : (((Znth v dist_data (0 : Int)) + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= ((Znth v dist_data (0 : Int)) + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_bfs_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src  <  nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> (src))
  ** (naive_C_Rules.IntArray.undef_seg retval 1 nv)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full_shape parent nv)
  ** (naive_C_Rules.IntArray.full_shape dist nv)
|--
  EX parent_data : (List Int), EX dist_data : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src  <  nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (((0 : Int) + 1) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (dist_data)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (0 : Int))) -> ((Znth j parent_data (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (0 : Int))) -> ((Znth j dist_data (0 : Int)) = (-1))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg retval (0 : Int) 1 (src :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.undef_seg retval 1 nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data)
  ** (naive_C_Rules.IntArray.full dist nv dist_data)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (retval : Int) ,
forall (PreH1 : (src <= INT_MAX)) (PreH2 : (src >= INT_MIN)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : ((0 : Int) <= src)) (PreH7 : (src  <  nv)) (PreH8 : (GraphPre nv edges)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> (src))
  ** (naive_C_Rules.IntArray.full_shape parent nv)
  ** (naive_C_Rules.IntArray.full_shape dist nv)
|--
  EX parent_data : (List Int), EX dist_data : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src  <  nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (((0 : Int) + 1) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (dist_data)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (0 : Int))) -> ((Znth j parent_data (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (0 : Int))) -> ((Znth j dist_data (0 : Int)) = (-1))) ”
  &&  (naive_C_Rules.IntArray.seg retval (0 : Int) 1 (src :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.full parent nv parent_data)
  ** (naive_C_Rules.IntArray.full dist nv dist_data)
)

theorem proof_of_bfs_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.bfs_entail_wit_1 := by
  change canonical_bfs_entail_wit_1
  unfold canonical_bfs_entail_wit_1
  right
  intro nv edges head_data to_data next_data src parent dist retval H1 H2 H3 H4 H5 H6 H7 H8 H9
  sep_apply (shape_values parent nv)
  Intros parents
  sep_apply (shape_values dist nv)
  Intros distances
  prop_apply (naive_C_Rules.IntArray.full_Zlength parent nv parents)
  prop_apply (naive_C_Rules.IntArray.full_Zlength dist nv distances)
  Intros
  have hsp:
    (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> (src))
  ** (naive_C_Rules.IntArray.full parent nv parents)
  ** (naive_C_Rules.IntArray.full dist nv distances)
    |-- (naive_C_Rules.IntArray.seg retval (0 : Int) 1 (src :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.full parent nv (parents))
  ** (naive_C_Rules.IntArray.full dist nv (distances)) := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (int_single_zero retval src)
    cancel
  have hp0 : (1 <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (nv <= 100000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((0 : Int) <= src) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (src  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (GraphPre nv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (((0 : Int) + 1) = 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : ((0 : Int) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (((@Zlength Int) ((parents))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (((@Zlength Int) ((distances))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (0 : Int))) -> ((Znth j (parents) (0 : Int)) = (-1))) := by
    intro j hj;omega
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (0 : Int))) -> ((Znth j (distances) (0 : Int)) = (-1))) := by
    intro j hj;omega
  have hresult :
    (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> (src))
  ** (naive_C_Rules.IntArray.full parent nv parents)
  ** (naive_C_Rules.IntArray.full dist nv distances)
    |-- EX parent_data : (List Int), EX dist_data : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src  <  nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (((0 : Int) + 1) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (dist_data)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (0 : Int))) -> ((Znth j parent_data (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (0 : Int))) -> ((Znth j dist_data (0 : Int)) = (-1))) ”
  &&  (naive_C_Rules.IntArray.seg retval (0 : Int) 1 (src :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.full parent nv parent_data)
  ** (naive_C_Rules.IntArray.full dist nv dist_data) := by
    intro heap hh
    exact ⟨parents,distances,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp heap hh⟩
  apply naive_C_Rules.toContext.derivable1_trans _ _ _ ?_ hresult
  solve | cancel | entailer!

private noncomputable def canonical_bfs_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i  <  nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src  <  nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (naive_C_Rules.IntArray.full parent nv ((@replace_Znth Int) (i) ((-1)) (parent_data)))
  ** (naive_C_Rules.IntArray.full dist nv ((@replace_Znth Int) (i) ((-1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.undef_seg q 1 nv)
|--
  EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src  <  nv) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (l = (0 : Int)) ” &&
  “ (r = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ (((@Zlength Int) (parent_data_2)) = nv) ” &&
  “ (((@Zlength Int) (dist_data_2)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (i + 1))) -> ((Znth j parent_data_2 (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (i + 1))) -> ((Znth j dist_data_2 (0 : Int)) = (-1))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.undef_seg q 1 nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data_2)
  ** (naive_C_Rules.IntArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i  <  nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src  <  nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (i + 1))) -> ((Znth j ((@replace_Znth Int) (i) ((-1)) (dist_data)) (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (i + 1))) -> ((Znth j ((@replace_Znth Int) (i) ((-1)) (parent_data)) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (i) ((-1)) (dist_data)))) = nv) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (i) ((-1)) (parent_data)))) = nv) ”
  &&  emp
)

theorem proof_of_bfs_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.bfs_entail_wit_2 := by
  change canonical_bfs_entail_wit_2
  unfold canonical_bfs_entail_wit_2
  right
  intro nv edges head_data to_data next_data src parent_data dist_data l r i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hp:=init_minus_step nv i parent_data H12 ⟨H10,H1⟩ H14
  have hd:=init_minus_step nv i dist_data H13 ⟨H10,H1⟩ H15
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (i + 1))) -> ((Znth j ((@replace_Znth Int) (i) ((-1)) (dist_data)) (0 : Int)) = (-1))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (i + 1))) -> ((Znth j ((@replace_Znth Int) (i) ((-1)) (parent_data)) (0 : Int)) = (-1))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) (((@replace_Znth Int) (i) ((-1)) (dist_data)))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (((@Zlength Int) (((@replace_Znth Int) (i) ((-1)) (parent_data)))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_bfs_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) (q : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src  <  nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  (naive_C_Rules.IntArray.full dist nv ((@replace_Znth Int) (src) ((0 : Int)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) 1 (src :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.undef_seg q 1 nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data)
|--
  EX queue_data : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= src) ” &&
  “ (src  <  nv) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int))  <  nv))) ” &&
  “ (BFSQueueState nv edges src l src queue_data parent_data_2 dist_data_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data_2)
  ** (naive_C_Rules.IntArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : ((0 : Int) <= src)) (PreH5 : (src  <  nv)) (PreH6 : (GraphPre nv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (l = (0 : Int))) (PreH9 : (r = 1)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : (((@Zlength Int) (parent_data)) = nv)) (PreH13 : (((@Zlength Int) (dist_data)) = nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  i)) -> ((Znth j parent_data (0 : Int)) = (-1)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  i)) -> ((Znth j dist_data (0 : Int)) = (-1)))) ,
  TT && emp 
|--
  “ (BFSQueueState nv edges src (0 : Int) src (src :: (@List.nil Int)) parent_data ((@replace_Znth Int) (src) ((0 : Int)) (dist_data))) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  1)) -> (((0 : Int) <= (Znth qindex (src :: (@List.nil Int)) (0 : Int))) ∧ ((Znth qindex (src :: (@List.nil Int)) (0 : Int))  <  ((@Zlength Int) (parent_data))))) ” &&
  “ (1 = ((@Zlength Int) ((src :: (@List.nil Int))))) ”
  &&  emp
)

theorem proof_of_bfs_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.bfs_entail_wit_3 := by
  change canonical_bfs_entail_wit_3
  unfold canonical_bfs_entail_wit_3
  right
  intro nv edges head_data to_data next_data src parent_data dist_data l r i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hnew:=bfs_initial nv src edges parent_data dist_data ⟨H4,H5⟩ H12 H13 (by intro j hj;apply H14;omega) (by intro j hj;apply H15;omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSQueueState nv edges src (0 : Int) src (src :: (@List.nil Int)) parent_data ((@replace_Znth Int) (src) ((0 : Int)) (dist_data))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  1)) -> (((0 : Int) <= (Znth qindex (src :: (@List.nil Int)) (0 : Int))) ∧ ((Znth qindex (src :: (@List.nil Int)) (0 : Int))  <  ((@Zlength Int) (parent_data))))) := by
    intro q hq
    have he:q=0:=by omega
    rw[he,Znth0_cons,H12];exact ⟨H4,H5⟩
  have hp2 : (1 = ((@Zlength Int) ((src :: (@List.nil Int))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_bfs_entail_wit_4_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) > (Znth far dist_data (0 : Int)))) (PreH2 : (l  <  r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far  <  nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int))  <  nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full dist nv dist_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int)  <  (l + 1)) ” &&
  “ ((l + 1) <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data_2))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= (Znth (l - (0 : Int)) queue_data (0 : Int))) ” &&
  “ ((Znth (l - (0 : Int)) queue_data (0 : Int))  <  nv) ” &&
  “ ((0 : Int) <= (Znth (l - (0 : Int)) queue_data (0 : Int))) ” &&
  “ ((Znth (l - (0 : Int)) queue_data (0 : Int))  <  nv) ” &&
  “ ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ” &&
  “ ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))  <  ((2 * nv) - 2)) ” &&
  “ (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data_2 (0 : Int))  <  (0 : Int))) -> (r  <  nv)) ” &&
  “ (BFSAdjState nv edges src (l + 1) (Znth (l - (0 : Int)) queue_data (0 : Int)) queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data_2)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data_2)
  ** (naive_C_Rules.IntArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) > (Znth far dist_data (0 : Int)))) (PreH2 : (l  <  r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far  <  nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int))  <  nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  TT && emp 
|--
  “ (BFSAdjState nv edges src (l + 1) (Znth (l - (0 : Int)) queue_data (0 : Int)) queue_data parent_data dist_data head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ” &&
  “ ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv)) ” &&
  “ (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))  <  ((2 * nv) - 2)) ” &&
  “ ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ”
  &&  emp
)

theorem proof_of_bfs_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.bfs_entail_wit_4_1 := by
  change canonical_bfs_entail_wit_4_1
  unfold canonical_bfs_entail_wit_4_1
  right
  intro nv edges head_data to_data next_data src queue_data parent_data dist_data l r far H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hv:=H13 l ⟨H7,H2⟩
  have hdl:=H14.2.1
  have hdv:=Znth_indep dist_data (Znth l queue_data 0) (-1) 0 (by rw[hdl];exact hv)
  have hdf:=Znth_indep dist_data far (-1) 0 (by rw[hdl];exact ⟨H11,H12⟩)
  simp only[Int.sub_zero] at H1
  have hnew:=bfs_adj_entry nv src l far (Znth l queue_data 0) edges queue_data parent_data dist_data head_data to_data next_data H5 H6 H14 (by omega) (by exact hv) (by rw[hdv];skip) (by
    intro q hq
    have hp:=H14.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    rw[hdf] at hp;rw[hdv];omega)
  have hb:=adjacency_head_facts nv (Znth l queue_data 0) edges head_data to_data next_data H6 hv
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSAdjState nv edges src (l + 1) (Znth (l - (0 : Int)) queue_data (0 : Int)) queue_data parent_data dist_data head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) := by
    simpa only[Int.sub_zero] using hnew
  have hp1 : ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv)) := by
    simp only[Int.sub_zero]
    intro h
    have hr:=unseen_head_queue_not_full nv src l far edges queue_data parent_data dist_data head_data to_data next_data H6 H14 (by omega) h.1 h.2
    omega
  have hp2 : (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) := by
    simp only[Int.sub_zero]
    intro h
    have ht:=hb.2 h
    exact ⟨⟨ht.1,ht.2.1⟩,ht.2.2⟩
  have hp3 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))  <  ((2 * nv) - 2)) := by
    simpa only[Int.sub_zero] using hb.1.2
  have hp4 : ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) := by
    simpa only[Int.sub_zero] using hb.1.1
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hsp heap hh⟩

private noncomputable def canonical_bfs_entail_wit_4_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) <= (Znth far dist_data (0 : Int)))) (PreH2 : (l  <  r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far  <  nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int))  <  nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full dist nv dist_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int)  <  (l + 1)) ” &&
  “ ((l + 1) <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data_2))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= (Znth (l - (0 : Int)) queue_data (0 : Int))) ” &&
  “ ((Znth (l - (0 : Int)) queue_data (0 : Int))  <  nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far  <  nv) ” &&
  “ ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ” &&
  “ ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))  <  ((2 * nv) - 2)) ” &&
  “ (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data_2 (0 : Int))  <  (0 : Int))) -> (r  <  nv)) ” &&
  “ (BFSAdjState nv edges src (l + 1) far queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data_2)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data_2)
  ** (naive_C_Rules.IntArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) ,
forall (PreH1 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) dist_data (0 : Int)) <= (Znth far dist_data (0 : Int)))) (PreH2 : (l  <  r)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= far)) (PreH12 : (far  <  nv)) (PreH13 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int))  <  nv)))) (PreH14 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  TT && emp 
|--
  “ (BFSAdjState nv edges src (l + 1) far queue_data parent_data dist_data head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ” &&
  “ ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv)) ” &&
  “ (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))  <  ((2 * nv) - 2)) ” &&
  “ ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) ”
  &&  emp
)

theorem proof_of_bfs_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.bfs_entail_wit_4_2 := by
  change canonical_bfs_entail_wit_4_2
  unfold canonical_bfs_entail_wit_4_2
  right
  intro nv edges head_data to_data next_data src queue_data parent_data dist_data l r far H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hv:=H13 l ⟨H7,H2⟩
  have hdl:=H14.2.1
  have hdv:=Znth_indep dist_data (Znth l queue_data 0) (-1) 0 (by rw[hdl];exact hv)
  have hdf:=Znth_indep dist_data far (-1) 0 (by rw[hdl];exact ⟨H11,H12⟩)
  simp only[Int.sub_zero] at H1
  have hnew:=bfs_adj_entry nv src l far far edges queue_data parent_data dist_data head_data to_data next_data H5 H6 H14 (by omega) (by exact ⟨H11,H12⟩) (by rw[hdv];rw[hdf];exact H1) (by
    intro q hq
    have hp:=H14.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    exact hp)
  have hb:=adjacency_head_facts nv (Znth l queue_data 0) edges head_data to_data next_data H6 hv
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSAdjState nv edges src (l + 1) far queue_data parent_data dist_data head_data to_data next_data (Znth (l - (0 : Int)) queue_data (0 : Int)) (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) := by
    simpa only[Int.sub_zero] using hnew
  have hp1 : ((((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv)) := by
    simp only[Int.sub_zero]
    intro h
    have hr:=unseen_head_queue_not_full nv src l far edges queue_data parent_data dist_data head_data to_data next_data H6 H14 (by omega) h.1 h.2
    omega
  have hp2 : (((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) := by
    simp only[Int.sub_zero]
    intro h
    have ht:=hb.2 h
    exact ⟨⟨ht.1,ht.2.1⟩,ht.2.2⟩
  have hp3 : ((Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))  <  ((2 * nv) - 2)) := by
    simpa only[Int.sub_zero] using hb.1.2
  have hp4 : ((-1) <= (Znth (Znth (l - (0 : Int)) queue_data (0 : Int)) head_data (0 : Int))) := by
    simpa only[Int.sub_zero] using hb.1.1
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hsp heap hh⟩

private noncomputable def canonical_bfs_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int)  <  l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v  <  nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far  <  nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e  <  ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) (r + 1) (queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg q (r + 1) nv)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full parent nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)))
  ** (naive_C_Rules.IntArray.full dist nv ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int)  <  l) ” &&
  “ (l <= (r + 1)) ” &&
  “ ((r + 1) = ((@Zlength Int) (queue_data_2))) ” &&
  “ ((r + 1) <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v  <  nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far  <  nv) ” &&
  “ ((-1) <= (Znth e next_data (0 : Int))) ” &&
  “ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2)) ” &&
  “ (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) dist_data_2 (0 : Int))  <  (0 : Int))) -> ((r + 1)  <  nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data v (Znth e next_data (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) (r + 1) queue_data_2)
  ** (naive_C_Rules.IntArray.undef_seg q (r + 1) nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data_2)
  ** (naive_C_Rules.IntArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int)  <  l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v  <  nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far  <  nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e  <  ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  TT && emp 
|--
  “ (BFSAdjState nv edges src l far (queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)) head_data to_data next_data v (Znth e next_data (0 : Int))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)) (0 : Int))  <  (0 : Int))) -> ((r + 1)  <  nv)) ” &&
  “ (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ ((r + 1) = ((@Zlength Int) ((queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_bfs_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.bfs_entail_wit_5_1 := by
  change canonical_bfs_entail_wit_5_1
  unfold canonical_bfs_entail_wit_5_1
  right
  intro nv edges head_data to_data next_data src queue_data parent_data dist_data l r v far e H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hnew:=bfs_adj_undiscovered_advance nv src l far v e edges queue_data parent_data dist_data head_data to_data next_data H5.1 H6 H19 H2 H1 (by have hr:=H18 ⟨H2,H1⟩;omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSAdjState nv edges src l far (queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (v) (parent_data)) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)) head_data to_data next_data v (Znth e next_data (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ((@replace_Znth Int) ((Znth e to_data (0 : Int))) (((Znth v dist_data (0 : Int)) + 1)) (dist_data)) (0 : Int))  <  (0 : Int))) -> ((r + 1)  <  nv)) := by
    intro h
    have hb:=hnew.2.2.2.2.2.2.1 h.1
    have hr:=bfs_unseen_length nv src (l-1) far (Znth (Znth e next_data 0) to_data 0) edges (queue_data++[Znth e to_data 0]) (replace_Znth (Znth e to_data 0) v parent_data) (replace_Znth (Znth e to_data 0) (Znth v dist_data 0+1) dist_data) hnew.1 hb h.2
    simp only[Zlength_app,Zlength_cons,Zlength_nil] at hr
    omega
  have hp2 : (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) := by
    intro hn
    have hc:=hnew.2.2.2.2.1
    exact adjacency_bounds nv edges head_data to_data next_data H6 (Znth e next_data 0) (by omega)
  have hp3 : ((r + 1) = ((@Zlength Int) ((queue_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int)))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_bfs_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int)  <  l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v  <  nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far  <  nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e  <  ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full dist nv dist_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int)  <  l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data_2))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v  <  nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far  <  nv) ” &&
  “ ((-1) <= (Znth e next_data (0 : Int))) ” &&
  “ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2)) ” &&
  “ (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) dist_data_2 (0 : Int))  <  (0 : Int))) -> (r  <  nv)) ” &&
  “ (BFSAdjState nv edges src l far queue_data_2 parent_data_2 dist_data_2 head_data to_data next_data v (Znth e next_data (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data_2)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data_2)
  ** (naive_C_Rules.IntArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int)) >= (0 : Int))) (PreH2 : (e ≠ (-1))) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 100000)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : ((0 : Int)  <  l)) (PreH8 : (l <= r)) (PreH9 : (r = ((@Zlength Int) (queue_data)))) (PreH10 : (r <= nv)) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v  <  nv)) (PreH13 : ((0 : Int) <= far)) (PreH14 : (far  <  nv)) (PreH15 : ((-1) <= e)) (PreH16 : (e  <  ((2 * nv) - 2))) (PreH17 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH18 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv))) (PreH19 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  TT && emp 
|--
  “ (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v (Znth e next_data (0 : Int))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv)) ” &&
  “ (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) ”
  &&  emp
)

theorem proof_of_bfs_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.bfs_entail_wit_5_2 := by
  change canonical_bfs_entail_wit_5_2
  unfold canonical_bfs_entail_wit_5_2
  right
  intro nv edges head_data to_data next_data src queue_data parent_data dist_data l r v far e H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hnew:=bfs_adj_existing_advance nv src l far v e edges queue_data parent_data dist_data head_data to_data next_data H5.1 H6 H19 H2 (by omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v (Znth e next_data (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv)) := by
    intro h
    have hb:=hnew.2.2.2.2.2.2.1 h.1
    have hr:=bfs_unseen_length nv src (l-1) far (Znth (Znth e next_data 0) to_data 0) edges queue_data parent_data dist_data hnew.1 hb h.2
    simp only[Zlength_app,Zlength_cons,Zlength_nil] at hr
    omega
  have hp2 : (((Znth e next_data (0 : Int)) ≠ (-1)) -> (((((0 : Int) <= (Znth (Znth e next_data (0 : Int)) to_data (0 : Int))) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth (Znth e next_data (0 : Int)) next_data (0 : Int)))) ∧ ((Znth (Znth e next_data (0 : Int)) next_data (0 : Int))  <  ((2 * nv) - 2)))) := by
    intro hn
    have hc:=hnew.2.2.2.2.1
    exact adjacency_bounds nv edges head_data to_data next_data H6 (Znth e next_data 0) (by omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_bfs_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) (q : Int) ,
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int)  <  l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v  <  nv)) (PreH12 : ((0 : Int) <= far)) (PreH13 : (far  <  nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e  <  ((2 * nv) - 2))) (PreH16 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH17 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data)
  ** (naive_C_Rules.IntArray.full dist nv dist_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= r) ” &&
  “ (r = ((@Zlength Int) (queue_data_2))) ” &&
  “ (r <= nv) ” &&
  “ ((0 : Int) <= far) ” &&
  “ (far  <  nv) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  r)) -> (((0 : Int) <= (Znth qindex queue_data_2 (0 : Int))) ∧ ((Znth qindex queue_data_2 (0 : Int))  <  nv))) ” &&
  “ (BFSQueueState nv edges src l far queue_data_2 parent_data_2 dist_data_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data_2)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data_2)
  ** (naive_C_Rules.IntArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (v : Int) (far : Int) (e : Int) ,
forall (PreH1 : (e = (-1))) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int)  <  l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v  <  nv)) (PreH12 : ((0 : Int) <= far)) (PreH13 : (far  <  nv)) (PreH14 : ((-1) <= e)) (PreH15 : (e  <  ((2 * nv) - 2))) (PreH16 : ((e ≠ (-1)) -> (((((0 : Int) <= (Znth e to_data (0 : Int))) ∧ ((Znth e to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth e next_data (0 : Int)))) ∧ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH17 : (((e ≠ (-1)) ∧ ((Znth (Znth e to_data (0 : Int)) dist_data (0 : Int))  <  (0 : Int))) -> (r  <  nv))) (PreH18 : (BFSAdjState nv edges src l far queue_data parent_data dist_data head_data to_data next_data v e)) ,
  TT && emp 
|--
  “ (BFSQueueState nv edges src l far queue_data parent_data dist_data) ” &&
  “ forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int))  <  nv))) ”
  &&  emp
)

theorem proof_of_bfs_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.bfs_entail_wit_6 := by
  change canonical_bfs_entail_wit_6
  unfold canonical_bfs_entail_wit_6
  right
  intro nv edges head_data to_data next_data src queue_data parent_data dist_data l r v far e H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hnew:=bfs_adj_close nv src l far v edges queue_data parent_data dist_data head_data to_data next_data (H1 ▸ H18)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSQueueState nv edges src l far queue_data parent_data dist_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int))  <  nv))) := by
    intro q hq
    exact (hnew.2.2.2.2.2.2.2.2.2.1 q (by omega)).1
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_bfs_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (parent : Int) (dist : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= far)) (PreH11 : (far  <  nv)) (PreH12 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int))  <  nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
  ** (naive_C_Rules.IntArray.full parent nv parent_data)
  ** (naive_C_Rules.IntArray.full dist nv dist_data)
|--
  EX queue_data_2 : (List Int), EX parent_data_2 : (List Int), EX dist_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (((@Zlength Int) (queue_data_2)) = nv) ” &&
  “ (BFSResult nv edges src parent_data_2 dist_data_2 far) ”
  &&  ((( &( "l" ) )) # Int |-> (nv))
  ** ((( &( "r" ) )) # Int |-> (nv))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full q nv queue_data_2)
  ** (naive_C_Rules.IntArray.full parent nv parent_data_2)
  ** (naive_C_Rules.IntArray.full dist nv dist_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (src : Int) (queue_data : (List Int)) (parent_data : (List Int)) (dist_data : (List Int)) (l : Int) (r : Int) (far : Int) (q : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l <= r)) (PreH8 : (r = ((@Zlength Int) (queue_data)))) (PreH9 : (r <= nv)) (PreH10 : ((0 : Int) <= far)) (PreH11 : (far  <  nv)) (PreH12 : forall (qindex : Int), ((((0 : Int) <= qindex) ∧ (qindex  <  r)) -> (((0 : Int) <= (Znth qindex queue_data (0 : Int))) ∧ ((Znth qindex queue_data (0 : Int))  <  nv)))) (PreH13 : (BFSQueueState nv edges src l far queue_data parent_data dist_data)) ,
  (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
|--
  EX queue_data_2 : (List Int),
  “ (r = nv) ” &&
  “ (l = nv) ” &&
  “ (1 <= nv) ” &&
  “ (((@Zlength Int) (queue_data_2)) = nv) ” &&
  “ (BFSResult nv edges src parent_data dist_data far) ”
  &&  (naive_C_Rules.IntArray.full q nv queue_data_2)
)

theorem proof_of_bfs_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.bfs_entail_wit_7 := by
  change canonical_bfs_entail_wit_7
  unfold canonical_bfs_entail_wit_7
  right
  intro nv edges head_data to_data next_data src queue_data parent_data dist_data l r far q H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hdone:=bfs_queue_complete_result nv src l far edges queue_data parent_data dist_data H4 H13 (by omega)
  have hr:r=nv:=by omega
  have hsp:
    (naive_C_Rules.IntArray.seg q (0 : Int) r queue_data)
  ** (naive_C_Rules.IntArray.undef_seg q r nv)
    |-- (naive_C_Rules.IntArray.full q nv (queue_data)) := by
    rw[hr,empty_undef_seg q nv]
    sep_apply (naive_C_Rules.IntArray.seg_to_full q 0 nv queue_data)
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    cancel
  have hp0 : (r = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (l = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (((@Zlength Int) ((queue_data))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (BFSResult nv edges src parent_data dist_data far) := by
    exact hdone.2
  intro heap hh
  exact ⟨queue_data,hp0,hp1,hp2,hp3,hp4,hsp heap hh⟩

private noncomputable def canonical_solver_safety_wit_22 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1)  <  nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (naive_C_Rules.IntArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1)  <  nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (naive_C_Rules.IntArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_22 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_safety_wit_22 := by
  change canonical_solver_safety_wit_22
  unfold canonical_solver_safety_wit_22
  right
  intro nv edges eu_data ev_data k eu ev head_p to_p next_p deg_p head_data to_done next_done degree_data i ec __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hi:0 ≤ i ∧ i < Zlength edges:=by rw[H6.2.1.2.1];omega
  have hb:=H17 i (by omega)
  have he:Znth i edges __default=(Znth i eu_data 0+1,Znth i ev_data 0+1):=by apply Prod.ext <;> dsimp only[Prod.fst,Prod.snd] <;> omega
  have hu:0 ≤ Znth i eu_data 0 ∧ Znth i eu_data 0 < nv:=by omega
  have hv:0 ≤ Znth i ev_data 0 ∧ Znth i ev_data 0 < nv:=by omega
  have hdu:=degree_prefix_bounds nv i (Znth i eu_data 0) edges degree_data H15 ⟨hi.1,le_of_lt hi.2⟩ hu
  have hdv:=degree_prefix_bounds nv i (Znth i ev_data 0) edges degree_data H15 ⟨hi.1,le_of_lt hi.2⟩ hv
  have hp0 : (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= ((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_24 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1)  <  nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.full deg_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))
  ** (naive_C_Rules.IntArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (naive_C_Rules.IntArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1)  <  nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.full deg_p nv ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))
  ** (naive_C_Rules.IntArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (naive_C_Rules.IntArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth i ev_data (0 : Int))))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** ((( &( "u" ) )) # Int |-> ((Znth i eu_data (0 : Int))))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ec" ) )) # Int |-> (((ec + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  “ (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_24 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_safety_wit_24 := by
  change canonical_solver_safety_wit_24
  unfold canonical_solver_safety_wit_24
  right
  intro nv edges eu_data ev_data k eu ev head_p to_p next_p deg_p head_data to_done next_done degree_data i ec __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hi:0 ≤ i ∧ i < Zlength edges:=by rw[H6.2.1.2.1];omega
  have hb:=H17 i (by omega)
  have he:Znth i edges __default=(Znth i eu_data 0+1,Znth i ev_data 0+1):=by apply Prod.ext <;> dsimp only[Prod.fst,Prod.snd] <;> omega
  have hu:0 ≤ Znth i eu_data 0 ∧ Znth i eu_data 0 < nv:=by omega
  have hv:0 ≤ Znth i ev_data 0 ∧ Znth i ev_data 0 < nv:=by omega
  have hdu:=degree_prefix_bounds nv i (Znth i eu_data 0) edges degree_data H15 ⟨hi.1,le_of_lt hi.2⟩ hu
  have hdv:=degree_prefix_bounds nv i (Znth i ev_data 0) edges degree_data H15 ⟨hi.1,le_of_lt hi.2⟩ hv
  have hrep:0 ≤ Znth (Znth i ev_data 0) (replace_Znth (Znth i eu_data 0) (Znth (Znth i eu_data 0) degree_data 0+1) degree_data) 0 ∧ Znth (Znth i ev_data 0) (replace_Znth (Znth i eu_data 0) (Znth (Znth i eu_data 0) degree_data 0+1) degree_data) 0 ≤ i+1:=by
    by_cases heq:Znth i eu_data 0=Znth i ev_data 0
    · rw[←heq,Znth_replace_Znth_Same 0 degree_data _ _ (by rw[H13];exact hu)];omega
    · rw[Znth_replace_Znth_Diff 0 degree_data _ _ _ (by rw[H13];exact hu) (by rw[H13];exact hv) heq];omega
  have hp0 : (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_4 ≠ (0 : Int))) (PreH2 : (retval_3 ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH11 : (Pre nv k edges)) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.undef_full retval_4 ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.undef_full retval_3 ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full retval_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
  ** (naive_C_Rules.IntArray.undef_full retval nv)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_3))
  ** ((( &( "nxt" ) )) # Ptr |-> (retval_4))
  ** ((( &( "deg" ) )) # Ptr |-> (retval_2))
|--
  EX head_p : Int, EX to_p : Int, EX next_p : Int, EX deg_p : Int, EX head_init : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ (GraphPre nv edges) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (head_init)) = (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (0 : Int))) -> ((Znth q head_init (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  ((( &( "nn" ) )) # Int |-> (nv))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.seg head_p (0 : Int) (0 : Int) head_init)
  ** (naive_C_Rules.IntArray.undef_seg head_p (0 : Int) nv)
  ** (naive_C_Rules.IntArray.undef_full to_p ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.undef_full next_p ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (k : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_4 ≠ (0 : Int))) (PreH2 : (retval_3 ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  ((@Zlength (Int × Int)) (edges)))) -> ((((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv)))) (PreH11 : (Pre nv k edges)) (PreH12 : (nn = nv)) (PreH13 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (0 : Int))) -> ((Znth q (@List.nil Int) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (GraphPre nv edges) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro nv edges eu_data ev_data nn k eu ev retval retval_2 retval_3 retval_4 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hg:=H11.2
  have hsp:
    (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
    |-- (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data) := by
    rw[H9]
    exact fun _ h=>h
  have hp0 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) := by
    intro j hj
    have hb:=H10 j (by omega)
    have he:=H15 j (by omega)
    omega
  have hp1 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (0 : Int))) -> ((Znth q (@List.nil Int) (0 : Int)) = (-1))) := by
    intro q hq;omega
  have hp2 : (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (GraphPre nv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i  <  nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.seg head_p (0 : Int) (i + 1) (head_init ++ ((-1) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg head_p (i + 1) nv)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.undef_full to_p ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.undef_full next_p ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_init_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ (GraphPre nv edges) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ (((@Zlength Int) (head_init_2)) = (i + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (i + 1))) -> ((Znth q head_init_2 (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.seg head_p_2 (0 : Int) (i + 1) head_init_2)
  ** (naive_C_Rules.IntArray.undef_seg head_p_2 (i + 1) nv)
  ** (naive_C_Rules.IntArray.undef_full to_p_2 ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.undef_full next_p_2 ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full deg_p_2 nv ((@repeat_Z Int) ((0 : Int)) (nv)))
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i  <  nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (i + 1))) -> ((Znth q (head_init ++ ((-1) :: (@List.nil Int))) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) ((head_init ++ ((-1) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro nv edges eu_data ev_data k head_init i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (i + 1))) -> ((Znth q (head_init ++ ((-1) :: (@List.nil Int))) (0 : Int)) = (-1))) := by
    intro q hq
    by_cases hqi:q < i
    · rw[nth_app_left head_init [-1] q 0 (by rw[H10];omega)];exact H11 q ⟨hq.1,hqi⟩
    · have he:q=Zlength head_init:=by omega
      rw[he,nth_snoc]
  have hp1 : (((@Zlength Int) ((head_init ++ ((-1) :: (@List.nil Int))))) = (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.seg head_p (0 : Int) i head_init)
  ** (naive_C_Rules.IntArray.undef_seg head_p i nv)
  ** (naive_C_Rules.IntArray.undef_full to_p ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.undef_full next_p ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full deg_p nv ((@repeat_Z Int) ((0 : Int)) (nv)))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data : (List Int), EX to_done : (List Int), EX next_done : (List Int), EX degree_data : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (nv - 1)) ” &&
  “ ((0 : Int) = (2 * (0 : Int))) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (next_done)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ (AdjacencyBuildState nv edges (0 : Int) head_data to_done next_done) ” &&
  “ (DegreePrefix nv edges (0 : Int) degree_data) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data)
  ** (naive_C_Rules.IntArray.seg to_p_2 (0 : Int) (0 : Int) to_done)
  ** (naive_C_Rules.IntArray.undef_seg to_p_2 (0 : Int) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg next_p_2 (0 : Int) (0 : Int) next_done)
  ** (naive_C_Rules.IntArray.undef_seg next_p_2 (0 : Int) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : (GraphPre nv edges)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nv)) (PreH10 : (((@Zlength Int) (head_init)) = i)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ (DegreePrefix nv edges (0 : Int) ((@repeat_Z Int) ((0 : Int)) (nv))) ” &&
  “ (AdjacencyBuildState nv edges (0 : Int) head_init (@List.nil Int) (@List.nil Int)) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (nv)))) = nv) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro nv edges eu_data ev_data k head_init i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hf:=H7.1.2.2.2.1
  have ha:=adjacency_empty nv edges head_init (by omega) (by omega) (by intro u hu;rw[Znth_indep head_init u (-1) 0 (by omega)];apply H11;omega)
  have hlen:Zlength (repeat_Z (0:Int) nv)=nv:=by simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg (by omega : 0 ≤ nv)]
  have hd:DegreePrefix nv edges 0 (repeat_Z 0 nv):=by
    refine ⟨hlen,?_⟩
    intro v hv
    simp only[repeat_Z,Znth_repeat,sublist,Int.toNat_zero,List.drop_zero,List.take_zero,Degree,List.filter_nil,Zlength_nil]
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : forall (index : Int), (CurrentEdgeFresh edges index) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (DegreePrefix nv edges (0 : Int) ((@repeat_Z Int) ((0 : Int)) (nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (AdjacencyBuildState nv edges (0 : Int) head_init (@List.nil Int) (@List.nil Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (nv)))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1)  <  nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.full deg_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))))
  ** (naive_C_Rules.IntArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (naive_C_Rules.IntArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_done_2 : (List Int), EX next_done_2 : (List Int), EX degree_data_2 : (List Int),
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (nv - 1)) ” &&
  “ (((ec + 1) + 1) = (2 * (i + 1))) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_done_2)) = ((ec + 1) + 1)) ” &&
  “ (((@Zlength Int) (next_done_2)) = ((ec + 1) + 1)) ” &&
  “ (((@Zlength Int) (degree_data_2)) = nv) ” &&
  “ (AdjacencyBuildState nv edges (i + 1) head_data_2 to_done_2 next_done_2) ” &&
  “ (DegreePrefix nv edges (i + 1) degree_data_2) ” &&
  “ forall (index : Int), (CurrentEdgeFresh edges index) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.seg to_p_2 (0 : Int) ((ec + 1) + 1) to_done_2)
  ** (naive_C_Rules.IntArray.undef_seg to_p_2 ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg next_p_2 (0 : Int) ((ec + 1) + 1) next_done_2)
  ** (naive_C_Rules.IntArray.undef_seg next_p_2 ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1)  <  nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ (DegreePrefix nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data))))) ” &&
  “ (AdjacencyBuildState nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))))) = nv) ” &&
  “ (((@Zlength Int) (((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) ” &&
  “ (((@Zlength Int) (((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))))) = nv) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro nv edges eu_data ev_data k head_data to_done next_done degree_data i ec __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hi:0 ≤ i ∧ i < Zlength edges:=by rw[H6.2.1.2.1];omega
  have hb:=H17 i (by omega)
  have he:Znth i edges __default=(Znth i eu_data 0+1,Znth i ev_data 0+1):=by apply Prod.ext <;> dsimp only[Prod.fst,Prod.snd] <;> omega
  have hu:0 ≤ Znth i eu_data 0 ∧ Znth i eu_data 0 < nv:=by omega
  have hv:0 ≤ Znth i ev_data 0 ∧ Znth i ev_data 0 < nv:=by omega
  have ha:=adjacency_extend nv i (Znth i eu_data 0) (Znth i ev_data 0) edges head_data to_done next_done __default hi he hu hv (H16 i) H14
  rw[Znth_indep head_data (Znth i eu_data 0) (-1) 0 (by rw[H10];exact hu),Znth_indep (replace_Znth (Znth i eu_data 0) (2*i) head_data) (Znth i ev_data 0) (-1) 0 (by rw[Zlength_replace_Znth,H10];exact hv)] at ha
  have hneq:Znth i eu_data 0≠Znth i ev_data 0:=by
    have hf:=H16 i hi
    rw[Znth_indep edges i (0,0) __default hi,he] at hf
    intro eq;exact hf.1 (by simp only[Prod.fst,Prod.snd];omega)
  have hd:=degree_prefix_extend nv i (Znth i eu_data 0) (Znth i ev_data 0) edges degree_data __default hi he hu hv hneq H15
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (DegreePrefix nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data))))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (AdjacencyBuildState nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int)))) := by
    simpa only[List.append_assoc,List.cons_append,List.nil_append] using ha
  have hp2 : (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)) (0 : Int)) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (((Znth (Znth i eu_data (0 : Int)) degree_data (0 : Int)) + 1)) (degree_data)))))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (((@Zlength Int) (((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (((@Zlength Int) (((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.seg to_p (0 : Int) ec to_done)
  ** (naive_C_Rules.IntArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg next_p (0 : Int) ec next_done)
  ** (naive_C_Rules.IntArray.undef_seg next_p ec ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data : (List Int), EX next_data : (List Int), EX degree_data_2 : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre nv k edges) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (degree_data : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= nv)) (PreH3 : (nv <= 100000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre nv k edges)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (nv - 1))) (PreH9 : (ec = (2 * i))) (PreH10 : (((@Zlength Int) (head_data)) = nv)) (PreH11 : (((@Zlength Int) (to_done)) = ec)) (PreH12 : (((@Zlength Int) (next_done)) = ec)) (PreH13 : (((@Zlength Int) (degree_data)) = nv)) (PreH14 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH15 : (DegreePrefix nv edges i degree_data)) (PreH16 : forall (index : Int), (CurrentEdgeFresh edges index)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (AdjacencyModel nv edges head_data to_done next_done) ” &&
  “ (GraphPre nv edges) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro nv edges eu_data ev_data k head_data to_done next_done degree_data i ec __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hi:i=nv-1:=by omega
  have ha:=adjacency_complete nv edges head_data to_done next_done H6.2.1.2.1 (hi ▸ H14)
  have hd:=hi ▸ H15
  have hg:=H6.2
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (DegreePrefix nv edges (nv - 1) degree_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (AdjacencyModel nv edges head_data to_done next_done) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (GraphPre nv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges (0 : Int) parent_data dist_data retval_3)) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (Pre nv k edges)) (PreH10 : (GraphPre nv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full retval nv parent_data)
  ** (naive_C_Rules.IntArray.full retval_2 nv dist_data)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
|--
  EX first_parent : (List Int), EX first_dist : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent first_dist retval_3) ” &&
  “ (1 = 1) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full_shape retval nv)
  ** (naive_C_Rules.IntArray.full_shape retval_2 nv)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges (0 : Int) parent_data dist_data retval_3)) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (Pre nv k edges)) (PreH10 : (GraphPre nv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (naive_C_Rules.IntArray.full retval nv parent_data)
  ** (naive_C_Rules.IntArray.full retval_2 nv dist_data)
|--
  EX first_parent : (List Int), EX first_dist : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent first_dist retval_3) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ”
  &&  (naive_C_Rules.IntArray.full_shape retval nv)
  ** (naive_C_Rules.IntArray.full_shape retval_2 nv)
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro nv edges k head_data to_data next_data degree_data ec retval retval_2 retval_3 parent_data dist_data H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hsp:
    (naive_C_Rules.IntArray.full retval nv parent_data)
  ** (naive_C_Rules.IntArray.full retval_2 nv dist_data)
    |-- (naive_C_Rules.IntArray.full_shape retval nv)
  ** (naive_C_Rules.IntArray.full_shape retval_2 nv) := by
    sep_apply (naive_C_Rules.IntArray.full_to_full_shape retval nv parent_data)
    sep_apply (naive_C_Rules.IntArray.full_to_full_shape retval_2 nv dist_data)
    cancel
  have hp0 : (BFSResult nv edges (0 : Int) (parent_data) (dist_data) retval_3) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (ec = ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (nv <= 100000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (1 <= k) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (k <= 1000000000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (GraphPre nv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : (DegreePrefix nv edges (nv - 1) degree_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨parent_data,dist_data,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges a parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full p nv parent_data)
  ** (naive_C_Rules.IntArray.full d nv dist_data)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent : (List Int), EX second_dist : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent second_dist retval) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a  <  nv) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval  <  nv) ” &&
  “ (ok = 1) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv second_parent)
  ** (naive_C_Rules.IntArray.full d nv second_dist)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges a parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (ok = 1)) (PreH4 : (ec = ((2 * nv) - 2))) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 100000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (GraphPre nv edges)) (PreH10 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH11 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  TT && emp 
|--
  “ (retval  <  nv) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (a  <  nv) ” &&
  “ ((0 : Int) <= a) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro nv edges k first_parent first_dist head_data to_data next_data degree_data a ok ec retval parent_data dist_data H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have ha:=H2.2.1
  have hb:=H1.2.1
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (retval  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= retval) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (a  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((0 : Int) <= a) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_8_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) ≠ (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a  <  nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b  <  nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (naive_C_Rules.IntArray.full d nv second_dist)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full p nv second_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (DiameterDecision k second_dist_2 b (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b  <  nv) ” &&
  “ (AncestorAfter second_parent_2 b (0 : Int) b) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv second_parent_2)
  ** (naive_C_Rules.IntArray.full d nv second_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) ≠ (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a  <  nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b  <  nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  TT && emp 
|--
  “ (AncestorAfter second_parent b (0 : Int) b) ” &&
  “ (DiameterDecision k second_dist b (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_8_1 := by
  change canonical_solver_entail_wit_8_1
  unfold canonical_solver_entail_wit_8_1
  right
  intro nv edges k first_parent first_dist second_parent second_dist head_data to_data next_data degree_data a b ok ec H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (AncestorAfter second_parent b (0 : Int) b) := by
    refine ⟨[b],rfl,?_,?_,?_⟩
    · simp only[Znth0_cons]
    · simp only[Znth0_cons]
    · intro i hi;omega
  have hp1 : (DiameterDecision k second_dist b (0 : Int)) := by
    exact Or.inl ⟨rfl,H1⟩
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_8_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) = (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a  <  nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b  <  nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  (naive_C_Rules.IntArray.full d nv second_dist)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full p nv second_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (DiameterDecision k second_dist_2 b ok) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b  <  nv) ” &&
  “ (AncestorAfter second_parent_2 b (0 : Int) b) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv second_parent_2)
  ** (naive_C_Rules.IntArray.full d nv second_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) ,
forall (PreH1 : ((Znth b second_dist (0 : Int)) = (2 * k))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : ((0 : Int) <= a)) (PreH5 : (a  <  nv)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b  <  nv)) (PreH8 : (ok = 1)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : (1 <= nv)) (PreH11 : (nv <= 100000)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (GraphPre nv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  TT && emp 
|--
  “ (AncestorAfter second_parent b (0 : Int) b) ” &&
  “ (DiameterDecision k second_dist b 1) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_8_2 := by
  change canonical_solver_entail_wit_8_2
  unfold canonical_solver_entail_wit_8_2
  right
  intro nv edges k first_parent first_dist second_parent second_dist head_data to_data next_data degree_data a b ok ec H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (AncestorAfter second_parent b (0 : Int) b) := by
    refine ⟨[b],rfl,?_,?_,?_⟩
    · simp only[Znth0_cons]
    · simp only[Znth0_cons]
    · intro i hi;omega
  have hp1 : (DiameterDecision k second_dist b 1) := by
    exact Or.inr ⟨rfl,H1⟩
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i  <  k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center  <  nv)) (PreH18 : (AncestorAfter second_parent b i center)) ,
  (naive_C_Rules.IntArray.full p nv second_parent)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full d nv second_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (DiameterDecision k second_dist_2 b ok) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= k) ” &&
  “ ((0 : Int) <= (Znth center second_parent (0 : Int))) ” &&
  “ ((Znth center second_parent (0 : Int))  <  nv) ” &&
  “ (AncestorAfter second_parent_2 b (i + 1) (Znth center second_parent (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv second_parent_2)
  ** (naive_C_Rules.IntArray.full d nv second_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) ,
forall (PreH1 : (i  <  k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center  <  nv)) (PreH18 : (AncestorAfter second_parent b i center)) ,
  TT && emp 
|--
  “ (AncestorAfter second_parent b (i + 1) (Znth center second_parent (0 : Int))) ” &&
  “ ((Znth center second_parent (0 : Int))  <  nv) ” &&
  “ ((0 : Int) <= (Znth center second_parent (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  intro nv edges k first_parent first_dist second_parent second_dist head_data to_data next_data degree_data a b ec ok i center H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have ha:=ancestor_after_extend second_parent b i center H14 (by rw[H4.1.1];exact ⟨H16,H17⟩) H18
  have hb:=ancestor_parent_bounds nv a b k i center ok edges second_parent second_dist H4 H13 H2 H11 ⟨H14,H1⟩ ⟨H16,H17⟩ H18
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (AncestorAfter second_parent b (i + 1) (Znth center second_parent (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((Znth center second_parent (0 : Int))  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((0 : Int) <= (Znth center second_parent (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center  <  nv)) (PreH18 : (AncestorAfter second_parent b i center)) (PreH19 : (ok ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full p nv second_parent)
  ** (naive_C_Rules.IntArray.full d nv second_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ok = 1) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= center) ” &&
  “ (center  <  nv) ” &&
  “ (AncestorAfter second_parent_2 b k center) ” &&
  “ ((Znth b second_dist_2 (0 : Int)) = (2 * k)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full_shape p nv)
  ** (naive_C_Rules.IntArray.full_shape d nv)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH8 : (ec = ((2 * nv) - 2))) (PreH9 : (1 <= nv)) (PreH10 : (nv <= 100000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (DiameterDecision k second_dist b ok)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= k)) (PreH16 : ((0 : Int) <= center)) (PreH17 : (center  <  nv)) (PreH18 : (AncestorAfter second_parent b i center)) (PreH19 : (ok ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full p nv second_parent)
  ** (naive_C_Rules.IntArray.full d nv second_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data) ” &&
  “ (ok = 1) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 100000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= center) ” &&
  “ (center  <  nv) ” &&
  “ (AncestorAfter second_parent_2 b k center) ” &&
  “ ((Znth b second_dist_2 (0 : Int)) = (2 * k)) ”
  &&  (naive_C_Rules.IntArray.full_shape p nv)
  ** (naive_C_Rules.IntArray.full_shape d nv)
)

theorem proof_of_solver_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_12 := by
  change canonical_solver_entail_wit_12
  unfold canonical_solver_entail_wit_12
  right
  intro nv edges k first_parent first_dist second_parent second_dist head_data to_data next_data degree_data a b ec ok i center p d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hd:=H13.resolve_left (by intro h;exact H2 h.1)
  have hi:i=k:=by omega
  have ha:=hi ▸ H18
  have hsp:
    (naive_C_Rules.IntArray.full p nv second_parent)
  ** (naive_C_Rules.IntArray.full d nv second_dist)
    |-- (naive_C_Rules.IntArray.full_shape p nv)
  ** (naive_C_Rules.IntArray.full_shape d nv) := by
    sep_apply (naive_C_Rules.IntArray.full_to_full_shape p nv second_parent)
    sep_apply (naive_C_Rules.IntArray.full_to_full_shape d nv second_dist)
    cancel
  have hp0 : (BFSResult nv edges (0 : Int) (first_parent) (first_dist) a) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (BFSResult nv edges a (second_parent) (second_dist) b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (GraphPre nv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (DegreePrefix nv edges (nv - 1) degree_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (ok = 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (1 <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (nv <= 100000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : (1 <= k) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (k <= 1000000000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (ec = ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : ((0 : Int) <= center) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : (center  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (AncestorAfter (second_parent) b k center) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp14 : ((Znth b (second_dist) (0 : Int)) = (2 * k)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨first_parent,first_dist,second_parent,second_dist,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_13_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (center : Int) (p : Int) (d : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges center parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ok = 1)) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (ec = ((2 * nv) - 2))) (PreH13 : ((0 : Int) <= center)) (PreH14 : (center  <  nv)) (PreH15 : (AncestorAfter second_parent b k center)) (PreH16 : ((Znth b second_dist (0 : Int)) = (2 * k))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full p nv parent_data)
  ** (naive_C_Rules.IntArray.full d nv dist_data)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent : (List Int), EX center_dist : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data_2 (0 : Int) ok) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** (naive_C_Rules.IntArray.full d nv center_dist)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ok : Int) (ec : Int) (center : Int) (retval : Int) (parent_data : (List Int)) (dist_data : (List Int)) ,
forall (PreH1 : (BFSResult nv edges center parent_data dist_data retval)) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ok = 1)) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (ec = ((2 * nv) - 2))) (PreH13 : ((0 : Int) <= center)) (PreH14 : (center  <  nv)) (PreH15 : (AncestorAfter second_parent b k center)) (PreH16 : ((Znth b second_dist (0 : Int)) = (2 * k))) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center parent_data dist_data degree_data (0 : Int) 1) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_13_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_13_1 := by
  change canonical_solver_entail_wit_13_1
  unfold canonical_solver_entail_wit_13_1
  right
  intro nv edges k first_parent first_dist second_parent second_dist head_data to_data next_data degree_data a b ok ec center retval parent_data dist_data H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSResult nv edges a (second_parent) (second_dist) b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((0 : Int) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (SolverDecision nv k edges (second_parent) (second_dist) b center parent_data dist_data degree_data (0 : Int) 1) := by
    right
    refine ⟨H16,H15,H1.1,Or.inr rfl,?_⟩
    constructor
    · intro _ v hv;omega
    · intro _;rfl
  intro heap hh
  exact ⟨second_parent,second_dist,hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_13_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ec = ((2 * nv) - 2))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= center)) (PreH16 : (center  <  nv)) (PreH17 : (AncestorAfter second_parent b i center)) (PreH18 : (ok = (0 : Int))) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full p nv second_parent)
  ** (naive_C_Rules.IntArray.full d nv second_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent : (List Int), EX center_dist : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data_2 (0 : Int) ok) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** (naive_C_Rules.IntArray.full d nv center_dist)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (ok : Int) (i : Int) (center : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH6 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH7 : (ec = ((2 * nv) - 2))) (PreH8 : (1 <= nv)) (PreH9 : (nv <= 100000)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (DiameterDecision k second_dist b ok)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= center)) (PreH16 : (center  <  nv)) (PreH17 : (AncestorAfter second_parent b i center)) (PreH18 : (ok = (0 : Int))) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center second_parent second_dist degree_data (0 : Int) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_13_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_13_2 := by
  change canonical_solver_entail_wit_13_2
  unfold canonical_solver_entail_wit_13_2
  right
  intro nv edges k first_parent first_dist second_parent second_dist head_data to_data next_data degree_data a b ec ok i center H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSResult nv edges a (second_parent) (second_dist) b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((0 : Int) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (SolverDecision nv k edges (second_parent) (second_dist) b center second_parent second_dist degree_data (0 : Int) (0 : Int)) := by
    left
    have hd:=H12.resolve_right (by intro h;omega)
    exact ⟨rfl,hd.2⟩
  intro heap hh
  exact ⟨second_parent,second_dist,hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_14_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) ≠ 1)) (PreH2 : ((Znth v center_dist (0 : Int)) = k)) (PreH3 : ((Znth v center_dist (0 : Int)) <= k)) (PreH4 : (v  <  nv)) (PreH5 : (ok ≠ (0 : Int))) (PreH6 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH7 : (BFSResult nv edges a second_parent second_dist b)) (PreH8 : (GraphPre nv edges)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : ((0 : Int) <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full d nv center_dist)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv center_parent_2)
  ** (naive_C_Rules.IntArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) ≠ 1)) (PreH2 : ((Znth v center_dist (0 : Int)) = k)) (PreH3 : ((Znth v center_dist (0 : Int)) <= k)) (PreH4 : (v  <  nv)) (PreH5 : (ok ≠ (0 : Int))) (PreH6 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH7 : (BFSResult nv edges a second_parent second_dist b)) (PreH8 : (GraphPre nv edges)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : ((0 : Int) <= v)) (PreH15 : (v <= nv)) (PreH16 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv (Znth v center_dist (0 : Int)) edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_14_1 := by
  change canonical_solver_entail_wit_14_1
  unfold canonical_solver_entail_wit_14_1
  right
  intro nv edges k first_parent first_dist second_parent second_dist center_parent center_dist head_data to_data next_data degree_data a b ec v ok center H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hnew:=solver_decision_fail nv k b center v ok edges second_parent second_dist center_parent center_dist degree_data (by omega) H5 H16 (by
    intro h;have he:=h.2.1 H2;omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSResult nv edges a (second_parent) (second_dist) b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((v + 1) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (SolverDecision nv (Znth v center_dist (0 : Int)) edges (second_parent) (second_dist) b center center_parent center_dist degree_data (v + 1) (0 : Int)) := by
    rw[H2];exact hnew
  intro heap hh
  exact ⟨second_parent,second_dist,hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_14_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) > k)) (PreH2 : (v  <  nv)) (PreH3 : (ok ≠ (0 : Int))) (PreH4 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH5 : (BFSResult nv edges a second_parent second_dist b)) (PreH6 : (GraphPre nv edges)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH11 : (ec = ((2 * nv) - 2))) (PreH12 : ((0 : Int) <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (naive_C_Rules.IntArray.full d nv center_dist)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv center_parent_2)
  ** (naive_C_Rules.IntArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) > k)) (PreH2 : (v  <  nv)) (PreH3 : (ok ≠ (0 : Int))) (PreH4 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH5 : (BFSResult nv edges a second_parent second_dist b)) (PreH6 : (GraphPre nv edges)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH11 : (ec = ((2 * nv) - 2))) (PreH12 : ((0 : Int) <= v)) (PreH13 : (v <= nv)) (PreH14 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_14_2 := by
  change canonical_solver_entail_wit_14_2
  unfold canonical_solver_entail_wit_14_2
  right
  intro nv edges k first_parent first_dist second_parent second_dist center_parent center_dist head_data to_data next_data degree_data a b ec v ok center H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hnew:=solver_decision_fail nv k b center v ok edges second_parent second_dist center_parent center_dist degree_data (by omega) H3 H14 (by
    intro h;have he:=h.1;omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSResult nv edges a (second_parent) (second_dist) b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((v + 1) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (SolverDecision nv k edges (second_parent) (second_dist) b center center_parent center_dist degree_data (v + 1) (0 : Int)) := by
    exact hnew
  intro heap hh
  exact ⟨second_parent,second_dist,hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_14_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int))  <  3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist (0 : Int))  <  k)) (PreH4 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH5 : ((Znth v center_dist (0 : Int)) <= k)) (PreH6 : (v  <  nv)) (PreH7 : (ok ≠ (0 : Int))) (PreH8 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH9 : (BFSResult nv edges a second_parent second_dist b)) (PreH10 : (GraphPre nv edges)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full d nv center_dist)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv center_parent_2)
  ** (naive_C_Rules.IntArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int))  <  3)) (PreH2 : (v = center)) (PreH3 : ((Znth v center_dist (0 : Int))  <  k)) (PreH4 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH5 : ((Znth v center_dist (0 : Int)) <= k)) (PreH6 : (v  <  nv)) (PreH7 : (ok ≠ (0 : Int))) (PreH8 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH9 : (BFSResult nv edges a second_parent second_dist b)) (PreH10 : (GraphPre nv edges)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= nv)) (PreH18 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (center + 1)) ” &&
  “ ((center + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (center + 1) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_14_3 := by
  change canonical_solver_entail_wit_14_3
  unfold canonical_solver_entail_wit_14_3
  right
  intro nv edges k first_parent first_dist second_parent second_dist center_parent center_dist head_data to_data next_data degree_data a b ec v ok center H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hnew:=solver_decision_fail nv k b center v ok edges second_parent second_dist center_parent center_dist degree_data (by omega) H7 H18 (by
    intro h;have he:=(h.2.2 H3).1 H2;omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSResult nv edges a (second_parent) (second_dist) b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= (center + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((center + 1) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (SolverDecision nv k edges (second_parent) (second_dist) b center center_parent center_dist degree_data (center + 1) (0 : Int)) := by
    simpa only[H2] using hnew
  intro heap hh
  exact ⟨second_parent,second_dist,hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_14_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int))  <  4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int))  <  k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v  <  nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full d nv center_dist)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv center_parent_2)
  ** (naive_C_Rules.IntArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int))  <  4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int))  <  k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v  <  nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_14_4 := by
  change canonical_solver_entail_wit_14_4
  unfold canonical_solver_entail_wit_14_4
  right
  intro nv edges k first_parent first_dist second_parent second_dist center_parent center_dist head_data to_data next_data degree_data a b ec v ok center H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hnew:=solver_decision_fail nv k b center v ok edges second_parent second_dist center_parent center_dist degree_data (by omega) H8 H19 (by
    intro h;have he:=(h.2.2 H4).2 H2;omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSResult nv edges a (second_parent) (second_dist) b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((v + 1) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (SolverDecision nv k edges (second_parent) (second_dist) b center center_parent center_dist degree_data (v + 1) (0 : Int)) := by
    exact hnew
  intro heap hh
  exact ⟨second_parent,second_dist,hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_14_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) >= 4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int))  <  k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v  <  nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full d nv center_dist)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) ok) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv center_parent_2)
  ** (naive_C_Rules.IntArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v degree_data (0 : Int)) >= 4)) (PreH2 : (v ≠ center)) (PreH3 : (v ≠ center)) (PreH4 : ((Znth v center_dist (0 : Int))  <  k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v  <  nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1) ok) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_14_5 := by
  change canonical_solver_entail_wit_14_5
  unfold canonical_solver_entail_wit_14_5
  right
  intro nv edges k first_parent first_dist second_parent second_dist center_parent center_dist head_data to_data next_data degree_data a b ec v ok center H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hnew:=solver_decision_pass nv k b center v ok edges second_parent second_dist center_parent center_dist degree_data (by omega) H8 H19 (by
    unfold HedgehogVertexOK
    constructor
    · omega
    constructor
    · intro he;omega
    · intro hlt;constructor <;> intro hv <;> omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSResult nv edges a (second_parent) (second_dist) b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((v + 1) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (SolverDecision nv k edges (second_parent) (second_dist) b center center_parent center_dist degree_data (v + 1) ok) := by
    exact hnew
  intro heap hh
  exact ⟨second_parent,second_dist,hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_14_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v = center)) (PreH2 : ((Znth v degree_data (0 : Int)) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist (0 : Int))  <  k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v  <  nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full d nv center_dist)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) ok) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv center_parent_2)
  ** (naive_C_Rules.IntArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : (v = center)) (PreH2 : ((Znth v degree_data (0 : Int)) >= 3)) (PreH3 : (v = center)) (PreH4 : ((Znth v center_dist (0 : Int))  <  k)) (PreH5 : ((Znth v center_dist (0 : Int)) ≠ k)) (PreH6 : ((Znth v center_dist (0 : Int)) <= k)) (PreH7 : (v  <  nv)) (PreH8 : (ok ≠ (0 : Int))) (PreH9 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH10 : (BFSResult nv edges a second_parent second_dist b)) (PreH11 : (GraphPre nv edges)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= nv)) (PreH19 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (center + 1)) ” &&
  “ ((center + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (center + 1) ok) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_14_6 := by
  change canonical_solver_entail_wit_14_6
  unfold canonical_solver_entail_wit_14_6
  right
  intro nv edges k first_parent first_dist second_parent second_dist center_parent center_dist head_data to_data next_data degree_data a b ec v ok center H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hnew:=solver_decision_pass nv k b center v ok edges second_parent second_dist center_parent center_dist degree_data (by omega) H8 H19 (by
    unfold HedgehogVertexOK
    constructor
    · omega
    constructor
    · intro he;omega
    · intro hlt;constructor <;> intro hv <;> omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSResult nv edges a (second_parent) (second_dist) b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= (center + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((center + 1) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (SolverDecision nv k edges (second_parent) (second_dist) b center center_parent center_dist degree_data (center + 1) ok) := by
    simpa only[H1] using hnew
  intro heap hh
  exact ⟨second_parent,second_dist,hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_14_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) >= k)) (PreH2 : ((Znth v degree_data (0 : Int)) = 1)) (PreH3 : ((Znth v center_dist (0 : Int)) = k)) (PreH4 : ((Znth v center_dist (0 : Int)) <= k)) (PreH5 : (v  <  nv)) (PreH6 : (ok ≠ (0 : Int))) (PreH7 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH8 : (BFSResult nv edges a second_parent second_dist b)) (PreH9 : (GraphPre nv edges)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH14 : (ec = ((2 * nv) - 2))) (PreH15 : ((0 : Int) <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (naive_C_Rules.IntArray.full d nv center_dist)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full p nv center_parent)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (BFSResult nv edges (0 : Int) first_parent_2 first_dist_2 a) ” &&
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ (GraphPre nv edges) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (DegreePrefix nv edges (nv - 1) degree_data_2) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv k edges second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 (v + 1) ok) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv center_parent_2)
  ** (naive_C_Rules.IntArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : ((Znth v center_dist (0 : Int)) >= k)) (PreH2 : ((Znth v degree_data (0 : Int)) = 1)) (PreH3 : ((Znth v center_dist (0 : Int)) = k)) (PreH4 : ((Znth v center_dist (0 : Int)) <= k)) (PreH5 : (v  <  nv)) (PreH6 : (ok ≠ (0 : Int))) (PreH7 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH8 : (BFSResult nv edges a second_parent second_dist b)) (PreH9 : (GraphPre nv edges)) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH14 : (ec = ((2 * nv) - 2))) (PreH15 : ((0 : Int) <= v)) (PreH16 : (v <= nv)) (PreH17 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (BFSResult nv edges a second_parent_2 second_dist_2 b) ” &&
  “ ((0 : Int) <= (v + 1)) ” &&
  “ ((v + 1) <= nv) ” &&
  “ (SolverDecision nv (Znth v center_dist (0 : Int)) edges second_parent_2 second_dist_2 b center center_parent center_dist degree_data (v + 1) ok) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_14_7 := by
  change canonical_solver_entail_wit_14_7
  unfold canonical_solver_entail_wit_14_7
  right
  intro nv edges k first_parent first_dist second_parent second_dist center_parent center_dist head_data to_data next_data degree_data a b ec v ok center H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hnew:=solver_decision_pass nv k b center v ok edges second_parent second_dist center_parent center_dist degree_data (by omega) H6 H17 (by
    unfold HedgehogVertexOK
    constructor
    · omega
    constructor
    · intro he;omega
    · intro hlt;constructor <;> intro hv <;> omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (BFSResult nv edges a (second_parent) (second_dist) b) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((v + 1) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (SolverDecision nv (Znth v center_dist (0 : Int)) edges (second_parent) (second_dist) b center center_parent center_dist degree_data (v + 1) ok) := by
    rw[H3];exact hnew
  intro heap hh
  exact ⟨second_parent,second_dist,hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_15_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v <= nv)) (PreH12 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (GraphPre nv edges) ” &&
  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv center_parent_2)
  ** (naive_C_Rules.IntArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : (ok = (0 : Int))) (PreH2 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH3 : (BFSResult nv edges a second_parent second_dist b)) (PreH4 : (GraphPre nv edges)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH9 : (ec = ((2 * nv) - 2))) (PreH10 : ((0 : Int) <= v)) (PreH11 : (v <= nv)) (PreH12 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent center_dist degree_data (0 : Int)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_15_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_15_1 := by
  change canonical_solver_entail_wit_15_1
  unfold canonical_solver_entail_wit_15_1
  right
  intro nv edges k first_parent first_dist second_parent second_dist center_parent center_dist head_data to_data next_data degree_data a b ec v ok center H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hd:=solver_rejection_complete nv k b center v edges second_parent second_dist center_parent center_dist degree_data H11 (H1 ▸ H12)
  have hc:SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data 0:=⟨H2,H3,H8,hd⟩
  have hspec:=solver_certificate_spec nv k a b center 0 edges first_parent first_dist second_parent second_dist center_parent center_dist degree_data H4 ⟨H5,H6⟩ hc
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (SolverCertificate nv k edges (first_parent) (first_dist) a (second_parent) (second_dist) b center center_parent center_dist degree_data (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨first_parent,first_dist,second_parent,second_dist,hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_15_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) (p : Int) (d : Int) ,
forall (PreH1 : (v >= nv)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH9 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH10 : (ec = ((2 * nv) - 2))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= nv)) (PreH13 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int), EX center_parent_2 : (List Int), EX center_dist_2 : (List Int), EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX deg_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX degree_data_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (GraphPre nv edges) ” &&
  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent_2 center_dist_2 degree_data_2 ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full deg_p_2 nv degree_data_2)
  ** (naive_C_Rules.IntArray.full p nv center_parent_2)
  ** (naive_C_Rules.IntArray.full d nv center_dist_2)
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (k : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (b : Int) (ec : Int) (v : Int) (ok : Int) (center : Int) ,
forall (PreH1 : (v >= nv)) (PreH2 : (ok ≠ (0 : Int))) (PreH3 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH4 : (BFSResult nv edges a second_parent second_dist b)) (PreH5 : (GraphPre nv edges)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH9 : (DegreePrefix nv edges (nv - 1) degree_data)) (PreH10 : (ec = ((2 * nv) - 2))) (PreH11 : ((0 : Int) <= v)) (PreH12 : (v <= nv)) (PreH13 : (SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data v ok)) ,
  TT && emp 
|--
  EX first_parent_2 : (List Int), EX first_dist_2 : (List Int), EX second_parent_2 : (List Int), EX second_dist_2 : (List Int),
  “ (SolverCertificate nv k edges first_parent_2 first_dist_2 a second_parent_2 second_dist_2 b center center_parent center_dist degree_data ok) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_15_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_entail_wit_15_2 := by
  change canonical_solver_entail_wit_15_2
  unfold canonical_solver_entail_wit_15_2
  right
  intro nv edges k first_parent first_dist second_parent second_dist center_parent center_dist head_data to_data next_data degree_data a b ec v ok center H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hv:v=nv:=by omega
  have hd:=hv ▸ H13
  have hc:SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok:=⟨H3,H4,H9,hd⟩
  have hspec:=solver_certificate_spec nv k a b center ok edges first_parent first_dist second_parent second_dist center_parent center_dist degree_data H5 ⟨H6,H7⟩ hc
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (SolverCertificate nv k edges (first_parent) (first_dist) a (second_parent) (second_dist) b center center_parent center_dist degree_data ok) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨first_parent,first_dist,second_parent,second_dist,hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (ptr : Int) (ptr_2 : Int) (ptr_3 : Int) (ptr_4 : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (ptr_3))
  ** ((( &( "deg" ) )) # Ptr |-> (ptr_4))
|--
  EX head_after : Int, EX to_after : Int, EX next_after : Int, EX deg_after : Int,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok) ”
  &&  (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_after))
  ** ((( &( "to" ) )) # Ptr |-> (to_after))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_after))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_after))
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
|--
  (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_data to_data next_data degree_data ec ok center b a H1 H2 H3 H4 H5 H6 H7
  have hsp:
    (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
    |-- (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data) := by
    rw[H4.1.2.1]
    exact fun _ h=>h
  intro heap hh
  exact hsp heap hh

private noncomputable def canonical_solver_partial_solve_wit_23_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH2 : (ok = 1)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 100000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (GraphPre nv edges)) (PreH9 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH10 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "b" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full_shape p nv)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full_shape d nv)
|--
  “ (a < nv) ” &&
  “ ((0 : Int) <= a) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (a : Int) (ok : Int) (ec : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ok <= INT_MAX)) (PreH5 : (nv <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (ec >= INT_MIN)) (PreH8 : (ok >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (a >= INT_MIN)) (PreH11 : (BFSResult nv edges (0 : Int) first_parent first_dist a)) (PreH12 : (ok = 1)) (PreH13 : (ec = ((2 * nv) - 2))) (PreH14 : (1 <= nv)) (PreH15 : (nv <= 100000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (GraphPre nv edges)) (PreH19 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH20 : (DegreePrefix nv edges (nv - 1) degree_data)) ,
  ((( &( "b" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full_shape p nv)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full_shape d nv)
|--
  “ ((0 : Int) <= a) ” &&
  “ (a < nv) ”
)

theorem proof_of_solver_partial_solve_wit_23_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_partial_solve_wit_23_pure := by
  change canonical_solver_partial_solve_wit_23_pure
  unfold canonical_solver_partial_solve_wit_23_pure
  right
  intro nv edges eu_data ev_data k eu ev first_parent first_dist head_p to_p next_p deg_p head_data to_data next_data degree_data a ok ec p d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have ha:=H11.2.1
  have hp0 : ((0 : Int) <= a) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (a  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_partial_solve_wit_34_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ ((0 : Int) <= nv) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (head_p : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ”
)

theorem proof_of_solver_partial_solve_wit_34_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_partial_solve_wit_34_pure := by
  change canonical_solver_partial_solve_wit_34_pure
  unfold canonical_solver_partial_solve_wit_34_pure
  right
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hn:=H18.1.1
  have hh:=H21.1
  have ht:=H21.2.1
  have hnxt:=H21.2.2.1
  have hd:=H19.2.2.1.1
  have hp:=H19.2.2.2
  have hp0 : ((0 : Int) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) (head_data)) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_partial_solve_wit_35_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (ptr : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (ptr : Int) (to_p : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ”
)

theorem proof_of_solver_partial_solve_wit_35_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_partial_solve_wit_35_pure := by
  change canonical_solver_partial_solve_wit_35_pure
  unfold canonical_solver_partial_solve_wit_35_pure
  right
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist ptr to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hn:=H18.1.1
  have hh:=H21.1
  have ht:=H21.2.1
  have hnxt:=H21.2.2.1
  have hd:=H19.2.2.1.1
  have hp:=H19.2.2.2
  have hp0 : ((0 : Int) <= ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_partial_solve_wit_36_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (ptr : Int) (ptr_2 : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (ptr : Int) (ptr_2 : Int) (next_p : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (next_p))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
)

theorem proof_of_solver_partial_solve_wit_36_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_partial_solve_wit_36_pure := by
  change canonical_solver_partial_solve_wit_36_pure
  unfold canonical_solver_partial_solve_wit_36_pure
  right
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist ptr ptr_2 next_p deg_p head_data to_data next_data degree_data ec ok center b a p d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hn:=H18.1.1
  have hh:=H21.1
  have ht:=H21.2.1
  have hnxt:=H21.2.2.1
  have hd:=H19.2.2.1.1
  have hp:=H19.2.2.2
  have hp0 : ((0 : Int) <= ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_partial_solve_wit_37_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (ptr : Int) (ptr_2 : Int) (ptr_3 : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (ptr_3))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (degree_data)) = nv) ” &&
  “ ((0 : Int) <= nv) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (ptr : Int) (ptr_2 : Int) (ptr_3 : Int) (deg_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (ptr_3))
  ** ((( &( "deg" ) )) # Ptr |-> (deg_p))
  ** (naive_C_Rules.IntArray.full deg_p nv degree_data)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (degree_data)) = nv) ”
)

theorem proof_of_solver_partial_solve_wit_37_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_partial_solve_wit_37_pure := by
  change canonical_solver_partial_solve_wit_37_pure
  unfold canonical_solver_partial_solve_wit_37_pure
  right
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist ptr ptr_2 ptr_3 deg_p head_data to_data next_data degree_data ec ok center b a p d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hn:=H18.1.1
  have hh:=H21.1
  have ht:=H21.2.1
  have hnxt:=H21.2.2.1
  have hd:=H19.2.2.1.1
  have hp:=H19.2.2.2
  have hp0 : ((0 : Int) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) (degree_data)) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_partial_solve_wit_38_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (ptr : Int) (ptr_2 : Int) (ptr_3 : Int) (ptr_4 : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (ptr_3))
  ** ((( &( "deg" ) )) # Ptr |-> (ptr_4))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (center_parent)) = nv) ” &&
  “ ((0 : Int) <= nv) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (ptr : Int) (ptr_2 : Int) (ptr_3 : Int) (ptr_4 : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (ptr_3))
  ** ((( &( "deg" ) )) # Ptr |-> (ptr_4))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (naive_C_Rules.IntArray.full p nv center_parent)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (center_parent)) = nv) ”
)

theorem proof_of_solver_partial_solve_wit_38_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_partial_solve_wit_38_pure := by
  change canonical_solver_partial_solve_wit_38_pure
  unfold canonical_solver_partial_solve_wit_38_pure
  right
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist ptr ptr_2 ptr_3 ptr_4 head_data to_data next_data degree_data ec ok center b a p d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  prop_apply (naive_C_Rules.IntArray.full_Zlength p nv center_parent)
  Intros
  have hn:=H18.1.1
  have hh:=H21.1
  have ht:=H21.2.1
  have hnxt:=H21.2.2.1
  have hd:=H19.2.2.1.1
  have hp:=H19.2.2.2
  have hp0 : ((0 : Int) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) (center_parent)) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  split_pures <;> dump_pre_spatial <;> assumption

private noncomputable def canonical_solver_partial_solve_wit_39_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (ptr : Int) (ptr_2 : Int) (ptr_3 : Int) (ptr_4 : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (GraphPre nv edges)) (PreH5 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (ptr_3))
  ** ((( &( "deg" ) )) # Ptr |-> (ptr_4))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ (((@Zlength Int) (center_dist)) = nv) ” &&
  “ ((0 : Int) <= nv) ”
) ∨
(
forall (nv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (k : Int) (eu : Int) (ev : Int) (first_parent : (List Int)) (first_dist : (List Int)) (second_parent : (List Int)) (second_dist : (List Int)) (center_parent : (List Int)) (center_dist : (List Int)) (ptr : Int) (ptr_2 : Int) (ptr_3 : Int) (ptr_4 : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (degree_data : (List Int)) (ec : Int) (ok : Int) (center : Int) (b : Int) (a : Int) (p : Int) (d : Int) ,
forall (PreH1 : (k <= 9223372036854775807)) (PreH2 : (k >= (-9223372036854775808))) (PreH3 : (a <= INT_MAX)) (PreH4 : (b <= INT_MAX)) (PreH5 : (center <= INT_MAX)) (PreH6 : (ok <= INT_MAX)) (PreH7 : (ec <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (a >= INT_MIN)) (PreH10 : (b >= INT_MIN)) (PreH11 : (center >= INT_MIN)) (PreH12 : (ok >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (nv >= INT_MIN)) (PreH15 : (1 <= k)) (PreH16 : (k <= 1000000000)) (PreH17 : (ec = ((2 * nv) - 2))) (PreH18 : (GraphPre nv edges)) (PreH19 : (SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok)) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.Spec  nv k edges ok)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) ,
  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "ok" ) )) # Int |-> (ok))
  ** ((( &( "center" ) )) # Int |-> (center))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "nxt" ) )) # Ptr |-> (ptr_3))
  ** ((( &( "deg" ) )) # Ptr |-> (ptr_4))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** (naive_C_Rules.IntArray.full d nv center_dist)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (center_dist)) = nv) ”
)

theorem proof_of_solver_partial_solve_wit_39_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_partial_solve_wit_39_pure := by
  change canonical_solver_partial_solve_wit_39_pure
  unfold canonical_solver_partial_solve_wit_39_pure
  right
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist ptr ptr_2 ptr_3 ptr_4 head_data to_data next_data degree_data ec ok center b a p d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  prop_apply (naive_C_Rules.IntArray.full_Zlength d nv center_dist)
  Intros
  have hn:=H18.1.1
  have hh:=H21.1
  have ht:=H21.2.1
  have hnxt:=H21.2.2.1
  have hd:=H19.2.2.1.1
  have hp:=H19.2.2.2
  have hp0 : ((0 : Int) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (((@Zlength Int) (center_dist)) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  split_pures <;> dump_pre_spatial <;> assumption

theorem proof_of_solver_safety_wit_52 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_safety_wit_52 := by
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data a b ec v ok center p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hn := PreH8.1.1
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_54 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_safety_wit_54 := by
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data a b ec v ok center p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  have hn := PreH6.1.1
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_56 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_safety_wit_56 := by
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data a b ec v ok center p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  have hn := PreH10.1.1
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_58 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_safety_wit_58 := by
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data a b ec v ok center p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  have hn := PreH11.1.1
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_60 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_safety_wit_60 := by
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data a b ec v ok center p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  have hn := PreH11.1.1
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_62 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_safety_wit_62 := by
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data a b ec v ok center p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  have hn := PreH11.1.1
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_64 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_goal.solver_safety_wit_64 := by
  intro nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data a b ec v ok center p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  have hn := PreH9.1.1
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_proof_manual
