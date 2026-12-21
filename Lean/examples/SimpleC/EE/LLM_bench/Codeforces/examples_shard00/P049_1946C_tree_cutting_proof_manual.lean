import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_feasible_safety_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_safety_wit_18 := by
  LLM_pre_process (omega)
  have hn : nv ≤ 100000 := PreH13.2.1
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega

theorem proof_of_feasible_safety_wit_20 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_safety_wit_20 := by
  LLM_pre_process (omega)
  have hn : nv ≤ 100000 := PreH13.2.1
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega

theorem proof_of_feasible_safety_wit_22 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_safety_wit_22 := by
  LLM_pre_process (omega)
  have hn : nv ≤ 100000 := PreH13.2.1
  split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega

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

theorem initial_parent (p n : Int) :
    naive_C_Rules.store_int p (-1) ** naive_C_Rules.IntArray.undef_seg p 1 n |--
      naive_C_Rules.IntArray.mixed_full p n (some (-1)::List.replicate (n-1).toNat none) := by
  change naive_C_Rules.store_int p (-1) ** naive_C_Rules.IntArray.undef_seg p 1 n |--
    naive_C_Rules.store_int (p+0*4) (-1) ** naive_C_Rules.IntArray.mixed_seg p 1 n (List.replicate (n-1).toNat none)
  simp only[Int.zero_mul,Int.add_zero]
  sep_apply (naive_C_Rules.IntArray.undef_seg_to_mixed_seg p 1 n)
  cancel

theorem replace_zero_bound (n : Int) (xs : List Int) (i j : Int) (hl : Zlength xs=n)
    (hb : ∀ q,0 ≤ q ∧ q < n  →  0 ≤ Znth q xs 0 ∧ Znth q xs 0 ≤ n)
    (hi : 0 ≤ i ∧ i < n) (hj : 0 ≤ j ∧ j < n) : 0 ≤ Znth j (replace_Znth i 0 xs) 0 ∧ Znth j (replace_Znth i 0 xs) 0 ≤ n := by
  by_cases he : i=j
  · subst j;rw[Znth_replace_Znth_Same 0 xs i 0 (by rw[hl];exact hi)];omega
  · rw[Znth_replace_Znth_Diff 0 xs i j 0 (by rw[hl];exact hi) (by rw[hl];exact hj) he];exact hb j hj

theorem cut_bound_zero_default (n cursor : Int) (parents order sizes : List Int) {edges : List (Int×Int)}
    (hr : RootedOrderModel n edges parents order) (hb : CutScanNodeBounds n cursor parents order sizes)
    (hv : ∀ j,0 ≤ j ∧ j < n  →  ((0 ≤ Znth j order 0 ∧ Znth j order 0 < n) ∧ -1 ≤ Znth j parents 0) ∧ Znth j parents 0 < n)
    (hc : cursor < n) :
    (0 ≤ cursor ∧ 0 ≤ Znth (Znth cursor order 0) parents 0)  → 
      Znth (Znth (Znth cursor order 0) parents 0) sizes 0+Znth (Znth cursor order 0) sizes 0 ≤ n := by
  intro h
  have hd:=Znth_indep parents (Znth cursor order 0) (-1) 0 (by rw[hr.2.1];exact (hv cursor ⟨h.1,hc⟩).1.1)
  have hbound:=hb.2.2 h.1 (by rw[hd];exact h.2)
  rw[hd] at hbound
  exact hbound


theorem int_single_zero (p v : Int) : naive_C_Rules.store_int p v |-- naive_C_Rules.IntArray.seg p 0 1 [v] := by
  have h:=naive_C_Rules.IntArray.seg_single p 0 v
  change naive_C_Rules.store_int (p+0*4) v |-- naive_C_Rules.IntArray.seg p 0 1 [v] at h
  simpa only[Int.zero_mul,Int.add_zero] using h

theorem traversal_vertex_bounds_default (n processed : Int) (edges : List (Int×Int)) (order : List Int) (parents : List (Option Int))
    (hs : TraversalState n edges processed order parents) (q : Int) (hq : 0 ≤ q ∧ q < Zlength order) (d : Option Int) :
    (0 ≤ Znth q order 0 ∧ Znth q order 0 < n) ∧ ∃ p,(Znth (Znth q order 0) parents d=some p ∧ -1 ≤ p) ∧ p < n := by
  obtain ⟨hv,p,⟨hc,hp0⟩,hp1⟩:=traversal_vertex_bounds n processed edges order parents hs q hq
  rw[Znth_indep parents (Znth q order 0) none d (by rw[hs.1];exact hv)] at hc
  exact ⟨hv,p,⟨hc,hp0⟩,hp1⟩

private noncomputable def canonical_feasible_safety_wit_14 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi  <  nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (naive_C_Rules.IntArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi  <  nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (naive_C_Rules.IntArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** ((( &( "v" ) )) # Int |-> ((Znth oi order_data (0 : Int))))
  ** ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "oi" ) )) # Int |-> (oi))
  ** ((( &( "components" ) )) # Int |-> ((components + 1)))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
|--
  “ (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) ”
)

theorem proof_of_feasible_safety_wit_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_safety_wit_14 := by
  change canonical_feasible_safety_wit_14
  unfold canonical_feasible_safety_wit_14
  left
  intro nv kv edges head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data minimum sizes oi components H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hkn:=H13.1
  have hnmax:=H13.2.1
  have hv:=(H16 oi ⟨H3,H7⟩).1.1
  have hpv:=H16 (Znth oi order_data 0) hv
  have hz:=Znth_replace_Znth_Same 0 sizes (Znth oi order_data 0) 0 (by rw[H10];exact hv)
  have hb:=replace_zero_bound nv sizes (Znth oi order_data 0) (Znth (Znth oi order_data 0) parent_data 0) H10 H11 hv ⟨H1,hpv.2⟩
  have hp0 : (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= ((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_feasible_safety_wit_24 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (oi  <  (0 : Int))) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : ((-1) <= oi)) (PreH5 : (oi  <  nv)) (PreH6 : ((0 : Int) <= components)) (PreH7 : (components <= ((nv - 1) - oi))) (PreH8 : (((@Zlength Int) (sizes)) = nv)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH10 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH15 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes)
|--
  “ ((kv + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (kv + 1)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (oi  <  (0 : Int))) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : ((-1) <= oi)) (PreH5 : (oi  <  nv)) (PreH6 : ((0 : Int) <= components)) (PreH7 : (components <= ((nv - 1) - oi))) (PreH8 : (((@Zlength Int) (sizes)) = nv)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH10 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH15 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "minimum" ) )) # Int |-> (minimum))
  ** ((( &( "components" ) )) # Int |-> (components))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes)
|--
  “ ((kv + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (kv + 1)) ”
)

theorem proof_of_feasible_safety_wit_24 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_safety_wit_24 := by
  change canonical_feasible_safety_wit_24
  unfold canonical_feasible_safety_wit_24
  left
  intro nv kv edges head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data minimum sizes oi components H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  have hkn:=H11.1
  have hnmax:=H11.2.1
  have hp0 : ((kv + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= (kv + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_feasible_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) ,
forall (PreH1 : (1 <= minimum)) (PreH2 : (minimum <= nv)) (PreH3 : (1 <= kv)) (PreH4 : (kv  <  nv)) (PreH5 : (nv <= 100000)) (PreH6 : (Pre nv kv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (RootedOrderModel nv edges parent_data order_data)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  EX initialized : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ (SizeInitializationState nv (0 : Int) initialized) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.seg size_p (0 : Int) (0 : Int) initialized)
  ** (naive_C_Rules.IntArray.undef_seg size_p (0 : Int) nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) ,
forall (PreH1 : (1 <= minimum)) (PreH2 : (minimum <= nv)) (PreH3 : (1 <= kv)) (PreH4 : (kv  <  nv)) (PreH5 : (nv <= 100000)) (PreH6 : (Pre nv kv edges)) (PreH7 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH8 : (RootedOrderModel nv edges parent_data order_data)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) ,
  TT && emp 
|--
  “ (SizeInitializationState nv (0 : Int) (@List.nil Int)) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_entail_wit_1 := by
  change canonical_feasible_entail_wit_1
  unfold canonical_feasible_entail_wit_1
  left
  intro nv kv edges head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data minimum H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hkn:=H6.1
  have hnmax:=H6.2.1
  have hinit:SizeInitializationState nv 0 []:=⟨by omega,rfl,by intro j hj;omega⟩
  have hsp:
    ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
    |-- ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.seg size_p (0 : Int) (0 : Int) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg size_p (0 : Int) nv) := by
    sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg size_p nv)
    rw[empty_int_seg size_p 0]
    cancel
  have hp0 : (1 <= minimum) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (minimum <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (SizeInitializationState nv (0 : Int) (([]:List Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (Pre nv kv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (RootedOrderModel nv edges parent_data order_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp heap hh⟩

private noncomputable def canonical_feasible_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i  <  nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) ,
  (naive_C_Rules.IntArray.seg size_p (0 : Int) (i + 1) (initialized ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg size_p (i + 1) nv)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
|--
  EX initialized_2 : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ (SizeInitializationState nv (i + 1) initialized_2) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.seg size_p (0 : Int) (i + 1) initialized_2)
  ** (naive_C_Rules.IntArray.undef_seg size_p (i + 1) nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i  <  nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) ,
  TT && emp 
|--
  “ (SizeInitializationState nv (i + 1) (initialized ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_entail_wit_2 := by
  change canonical_feasible_entail_wit_2
  unfold canonical_feasible_entail_wit_2
  left
  intro nv kv edges head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data minimum initialized i H1 H2 H3 H4 H5 H6 H7 H8
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hkn:=H5.1
  have hnmax:=H5.2.1
  have hnew:=size_init_step nv i initialized H4 H1
  have hsp:
    (naive_C_Rules.IntArray.seg size_p (0 : Int) (i + 1) (initialized ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg size_p (i + 1) nv)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
    |-- ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.seg size_p (0 : Int) (i + 1) (initialized++[1]))
  ** (naive_C_Rules.IntArray.undef_seg size_p (i + 1) nv) := by
    cancel
  have hp0 : (1 <= minimum) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (minimum <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (SizeInitializationState nv (i + 1) (initialized++[1])) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (Pre nv kv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (RootedOrderModel nv edges parent_data order_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨initialized++[1],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp heap hh⟩

private noncomputable def canonical_feasible_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.seg size_p (0 : Int) i initialized)
  ** (naive_C_Rules.IntArray.undef_seg size_p i nv)
|--
  EX sizes : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (nv - 1)) ” &&
  “ ((nv - 1)  <  nv) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((nv - 1) - (nv - 1))) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ ((((nv - 1) >= (0 : Int)) ∧ ((Znth (Znth (nv - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (nv - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth (nv - 1) order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ” &&
  “ (CutScanState nv kv edges minimum (nv - 1) (0 : Int) parent_data order_data sizes) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (initialized : (List Int)) (i : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= minimum)) (PreH3 : (minimum <= nv)) (PreH4 : (SizeInitializationState nv i initialized)) (PreH5 : (Pre nv kv edges)) (PreH6 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH7 : (RootedOrderModel nv edges parent_data order_data)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) ,
  (naive_C_Rules.IntArray.seg size_p (0 : Int) i initialized)
  ** (naive_C_Rules.IntArray.undef_seg size_p i nv)
|--
  EX sizes : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (nv - 1)) ” &&
  “ ((nv - 1)  <  nv) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((nv - 1) - (nv - 1))) ” &&
  “ (((@Zlength Int) (sizes)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv))) ” &&
  “ ((((nv - 1) >= (0 : Int)) ∧ ((Znth (Znth (nv - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (nv - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth (nv - 1) order_data (0 : Int)) sizes (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ” &&
  “ (CutScanState nv kv edges minimum (nv - 1) (0 : Int) parent_data order_data sizes) ”
  &&  (naive_C_Rules.IntArray.full size_p nv sizes)
)

theorem proof_of_feasible_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_entail_wit_3 := by
  change canonical_feasible_entail_wit_3
  unfold canonical_feasible_entail_wit_3
  left
  intro nv kv edges head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data minimum initialized i H1 H2 H3 H4 H5 H6 H7 H8
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hkn:=H5.1
  have hnmax:=H5.2.1
  obtain ⟨hi,hl,hone⟩:=size_init_finish nv i initialized H4 H1
  have hnew:=cut_initial nv kv minimum edges parent_data order_data initialized H5 H7 H8 ⟨H2,H3⟩ hl hone
  have hnb:=hnew.2.2.2.2.2.1
  have hbound:∀ j,0 ≤ j ∧ j < nv  →  0 ≤ Znth j initialized 0 ∧ Znth j initialized 0 ≤ nv:=hnb.2.1
  have hadd:=cut_bound_zero_default nv (nv-1) parent_data order_data initialized H7 hnb H8 (by omega)
  have hsp:
    ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.seg size_p (0 : Int) i initialized)
  ** (naive_C_Rules.IntArray.undef_seg size_p i nv)
    |-- ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv (initialized)) := by
    rw[hi,empty_undef_seg size_p nv]
    sep_apply (naive_C_Rules.IntArray.seg_to_full size_p 0 nv initialized)
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    cancel
  have hp0 : (1 <= minimum) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (minimum <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((-1) <= (nv - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((nv - 1)  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((0 : Int) <= ((nv - 1) - (nv - 1))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength Int) ((initialized))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j (initialized) (0 : Int))) ∧ ((Znth j (initialized) (0 : Int)) <= nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : ((((nv - 1) >= (0 : Int)) ∧ ((Znth (Znth (nv - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (nv - 1) order_data (0 : Int)) parent_data (0 : Int)) (initialized) (0 : Int)) + (Znth (Znth (nv - 1) order_data (0 : Int)) (initialized) (0 : Int))) <= nv)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (Pre nv kv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : (RootedOrderModel nv edges parent_data order_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (CutScanState nv kv edges minimum (nv - 1) (0 : Int) parent_data order_data (initialized)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨initialized,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_feasible_entail_wit_4_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi  <  nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (naive_C_Rules.IntArray.full size_p nv ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))))
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
|--
  EX sizes_2 : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (oi - 1)) ” &&
  “ ((oi - 1)  <  nv) ” &&
  “ ((0 : Int) <= (components + 1)) ” &&
  “ ((components + 1) <= ((nv - 1) - (oi - 1))) ” &&
  “ (((@Zlength Int) (sizes_2)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes_2 (0 : Int))) ∧ ((Znth j sizes_2 (0 : Int)) <= nv))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes_2 (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) sizes_2 (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ” &&
  “ (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data sizes_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes_2)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi  <  nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  TT && emp 
|--
  “ (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes))))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int))) <= nv)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) (0 : Int)) <= nv))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))))) = nv) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_entail_wit_4_1 := by
  change canonical_feasible_entail_wit_4_1
  unfold canonical_feasible_entail_wit_4_1
  left
  intro nv kv edges head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data minimum sizes oi components H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hkn:=H13.1
  have hnmax:=H13.2.1
  have hv:=(H16 oi ⟨H3,H7⟩).1.1
  have hd:=Znth_indep parent_data (Znth oi order_data 0) (-1) 0 (by rw[H15.2.1];exact hv)
  have hnew:=cut_advance nv kv minimum oi components (components+1) edges parent_data order_data sizes (replace_Znth (Znth oi order_data 0) 0 sizes) (replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0+Znth (Znth oi order_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0) (replace_Znth (Znth oi order_data 0) 0 sizes)) H3 H17 (Or.inl ⟨H2,rfl,rfl⟩) (Or.inl ⟨by rw[hd];exact H1,by first | rw[hd] | rfl⟩)
  have hnb:=hnew.2.2.2.2.2.1
  have hlen:=hnb.1
  have hbound:=hnb.2.1
  have hadd:=cut_bound_zero_default nv (oi-1) parent_data order_data (replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0+Znth (Znth oi order_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0) (replace_Znth (Znth oi order_data 0) 0 sizes)) H15 hnb H16 (by omega)
  have hsp:
    (naive_C_Rules.IntArray.full size_p nv ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)))) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))))
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
    |-- ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0+Znth (Znth oi order_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0) (replace_Znth (Znth oi order_data 0) 0 sizes)))) := by
    cancel
  have hp0 : (1 <= minimum) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (minimum <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((-1) <= (oi - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((oi - 1)  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((0 : Int) <= (components + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((components + 1) <= ((nv - 1) - (oi - 1))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength Int) (((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0+Znth (Znth oi order_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0) (replace_Znth (Znth oi order_data 0) 0 sizes))))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0+Znth (Znth oi order_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0) (replace_Znth (Znth oi order_data 0) 0 sizes))) (0 : Int))) ∧ ((Znth j ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0+Znth (Znth oi order_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0) (replace_Znth (Znth oi order_data 0) 0 sizes))) (0 : Int)) <= nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0+Znth (Znth oi order_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0) (replace_Znth (Znth oi order_data 0) 0 sizes))) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0+Znth (Znth oi order_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0) (replace_Znth (Znth oi order_data 0) 0 sizes))) (0 : Int))) <= nv)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (Pre nv kv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : (RootedOrderModel nv edges parent_data order_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0+Znth (Znth oi order_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0) (replace_Znth (Znth oi order_data 0) 0 sizes)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨(replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0+Znth (Znth oi order_data 0) (replace_Znth (Znth oi order_data 0) 0 sizes) 0) (replace_Znth (Znth oi order_data 0) 0 sizes)),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_feasible_entail_wit_4_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))  <  minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi  <  nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (naive_C_Rules.IntArray.full size_p nv ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)))
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
|--
  EX sizes_2 : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (oi - 1)) ” &&
  “ ((oi - 1)  <  nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - (oi - 1))) ” &&
  “ (((@Zlength Int) (sizes_2)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes_2 (0 : Int))) ∧ ((Znth j sizes_2 (0 : Int)) <= nv))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes_2 (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) sizes_2 (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ” &&
  “ (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data sizes_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes_2)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))  <  minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi  <  nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  TT && emp 
|--
  “ (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int))) <= nv)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)) (0 : Int)) <= nv))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)))) = nv) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_entail_wit_4_2 := by
  change canonical_feasible_entail_wit_4_2
  unfold canonical_feasible_entail_wit_4_2
  left
  intro nv kv edges head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data minimum sizes oi components H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hkn:=H13.1
  have hnmax:=H13.2.1
  have hv:=(H16 oi ⟨H3,H7⟩).1.1
  have hd:=Znth_indep parent_data (Znth oi order_data 0) (-1) 0 (by rw[H15.2.1];exact hv)
  have hnew:=cut_advance nv kv minimum oi components components edges parent_data order_data sizes sizes (replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) sizes 0+Znth (Znth oi order_data 0) sizes 0) sizes) H3 H17 (Or.inr ⟨H2,rfl,rfl⟩) (Or.inl ⟨by rw[hd];exact H1,by first | rw[hd] | rfl⟩)
  have hnb:=hnew.2.2.2.2.2.1
  have hlen:=hnb.1
  have hbound:=hnb.2.1
  have hadd:=cut_bound_zero_default nv (oi-1) parent_data order_data (replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) sizes 0+Znth (Znth oi order_data 0) sizes 0) sizes) H15 hnb H16 (by omega)
  have hsp:
    (naive_C_Rules.IntArray.full size_p nv ((@replace_Znth Int) ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))) (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)))) (sizes)))
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
    |-- ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) sizes 0+Znth (Znth oi order_data 0) sizes 0) sizes))) := by
    cancel
  have hp0 : (1 <= minimum) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (minimum <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((-1) <= (oi - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((oi - 1)  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((0 : Int) <= components) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (components <= ((nv - 1) - (oi - 1))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength Int) (((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) sizes 0+Znth (Znth oi order_data 0) sizes 0) sizes)))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) sizes 0+Znth (Znth oi order_data 0) sizes 0) sizes)) (0 : Int))) ∧ ((Znth j ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) sizes 0+Znth (Znth oi order_data 0) sizes 0) sizes)) (0 : Int)) <= nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) sizes 0+Znth (Znth oi order_data 0) sizes 0) sizes)) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) sizes 0+Znth (Znth oi order_data 0) sizes 0) sizes)) (0 : Int))) <= nv)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (Pre nv kv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : (RootedOrderModel nv edges parent_data order_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data ((replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) sizes 0+Znth (Znth oi order_data 0) sizes 0) sizes))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨(replace_Znth (Znth (Znth oi order_data 0) parent_data 0) (Znth (Znth (Znth oi order_data 0) parent_data 0) sizes 0+Znth (Znth oi order_data 0) sizes 0) sizes),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_feasible_entail_wit_4_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi  <  nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
|--
  EX sizes_2 : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (oi - 1)) ” &&
  “ ((oi - 1)  <  nv) ” &&
  “ ((0 : Int) <= (components + 1)) ” &&
  “ ((components + 1) <= ((nv - 1) - (oi - 1))) ” &&
  “ (((@Zlength Int) (sizes_2)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes_2 (0 : Int))) ∧ ((Znth j sizes_2 (0 : Int)) <= nv))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes_2 (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) sizes_2 (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ” &&
  “ (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data sizes_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes_2)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int)) >= minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi  <  nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  TT && emp 
|--
  “ (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) <= nv)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int))) ∧ ((Znth j ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)) (0 : Int)) <= nv))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))) = nv) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_4_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_entail_wit_4_3 := by
  change canonical_feasible_entail_wit_4_3
  unfold canonical_feasible_entail_wit_4_3
  left
  intro nv kv edges head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data minimum sizes oi components H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hkn:=H13.1
  have hnmax:=H13.2.1
  have hv:=(H16 oi ⟨H3,H7⟩).1.1
  have hd:=Znth_indep parent_data (Znth oi order_data 0) (-1) 0 (by rw[H15.2.1];exact hv)
  have hnew:=cut_advance nv kv minimum oi components (components+1) edges parent_data order_data sizes (replace_Znth (Znth oi order_data 0) 0 sizes) (replace_Znth (Znth oi order_data 0) 0 sizes) H3 H17 (Or.inl ⟨H2,rfl,rfl⟩) (Or.inr ⟨by rw[hd];exact H1,by first | rw[hd] | rfl⟩)
  have hnb:=hnew.2.2.2.2.2.1
  have hlen:=hnb.1
  have hbound:=hnb.2.1
  have hadd:=cut_bound_zero_default nv (oi-1) parent_data order_data (replace_Znth (Znth oi order_data 0) 0 sizes) H15 hnb H16 (by omega)
  have hsp:
    (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full size_p nv ((@replace_Znth Int) ((Znth oi order_data (0 : Int))) ((0 : Int)) (sizes)))
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
    |-- ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv ((replace_Znth (Znth oi order_data 0) 0 sizes))) := by
    cancel
  have hp0 : (1 <= minimum) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (minimum <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((-1) <= (oi - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((oi - 1)  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((0 : Int) <= (components + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((components + 1) <= ((nv - 1) - (oi - 1))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength Int) (((replace_Znth (Znth oi order_data 0) 0 sizes)))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j ((replace_Znth (Znth oi order_data 0) 0 sizes)) (0 : Int))) ∧ ((Znth j ((replace_Znth (Znth oi order_data 0) 0 sizes)) (0 : Int)) <= nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) ((replace_Znth (Znth oi order_data 0) 0 sizes)) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) ((replace_Znth (Znth oi order_data 0) 0 sizes)) (0 : Int))) <= nv)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (Pre nv kv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : (RootedOrderModel nv edges parent_data order_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (CutScanState nv kv edges minimum (oi - 1) (components + 1) parent_data order_data ((replace_Znth (Znth oi order_data 0) 0 sizes))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨(replace_Znth (Znth oi order_data 0) 0 sizes),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_feasible_entail_wit_4_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))  <  minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi  <  nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
|--
  EX sizes_2 : (List Int),
  “ (1 <= minimum) ” &&
  “ (minimum <= nv) ” &&
  “ ((-1) <= (oi - 1)) ” &&
  “ ((oi - 1)  <  nv) ” &&
  “ ((0 : Int) <= components) ” &&
  “ (components <= ((nv - 1) - (oi - 1))) ” &&
  “ (((@Zlength Int) (sizes_2)) = nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes_2 (0 : Int))) ∧ ((Znth j sizes_2 (0 : Int)) <= nv))) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes_2 (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) sizes_2 (0 : Int))) <= nv)) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ” &&
  “ (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data sizes_2) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes_2)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int))  <  (0 : Int))) (PreH2 : ((Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))  <  minimum)) (PreH3 : (oi >= (0 : Int))) (PreH4 : (1 <= minimum)) (PreH5 : (minimum <= nv)) (PreH6 : ((-1) <= oi)) (PreH7 : (oi  <  nv)) (PreH8 : ((0 : Int) <= components)) (PreH9 : (components <= ((nv - 1) - oi))) (PreH10 : (((@Zlength Int) (sizes)) = nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH12 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH13 : (Pre nv kv edges)) (PreH14 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH15 : (RootedOrderModel nv edges parent_data order_data)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH17 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  TT && emp 
|--
  “ (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data sizes) ” &&
  “ ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) sizes (0 : Int))) <= nv)) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_4_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_entail_wit_4_4 := by
  change canonical_feasible_entail_wit_4_4
  unfold canonical_feasible_entail_wit_4_4
  left
  intro nv kv edges head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data minimum sizes oi components H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hkn:=H13.1
  have hnmax:=H13.2.1
  have hv:=(H16 oi ⟨H3,H7⟩).1.1
  have hd:=Znth_indep parent_data (Znth oi order_data 0) (-1) 0 (by rw[H15.2.1];exact hv)
  have hnew:=cut_advance nv kv minimum oi components components edges parent_data order_data sizes sizes sizes H3 H17 (Or.inr ⟨H2,rfl,rfl⟩) (Or.inr ⟨by rw[hd];exact H1,by first | rw[hd] | rfl⟩)
  have hnb:=hnew.2.2.2.2.2.1
  have hlen:=hnb.1
  have hbound:=hnb.2.1
  have hadd:=cut_bound_zero_default nv (oi-1) parent_data order_data sizes H15 hnb H16 (by omega)
  have hsp:
    (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
    |-- ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv (sizes)) := by
    cancel
  have hp0 : (1 <= minimum) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (minimum <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((-1) <= (oi - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((oi - 1)  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((0 : Int) <= components) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (components <= ((nv - 1) - (oi - 1))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength Int) ((sizes))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j (sizes) (0 : Int))) ∧ ((Znth j (sizes) (0 : Int)) <= nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : ((((oi - 1) >= (0 : Int)) ∧ ((Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth (oi - 1) order_data (0 : Int)) parent_data (0 : Int)) (sizes) (0 : Int)) + (Znth (Znth (oi - 1) order_data (0 : Int)) (sizes) (0 : Int))) <= nv)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (Pre nv kv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : (RootedOrderModel nv edges parent_data order_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (CutScanState nv kv edges minimum (oi - 1) components parent_data order_data (sizes)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨sizes,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_feasible_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (components  <  (kv + 1))) (PreH2 : (oi  <  (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi  <  nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (components  <  (kv + 1))) (PreH2 : (oi  <  (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi  <  nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (naive_C_Rules.IntArray.full size_p nv sizes)
|--
  “ (((0 : Int) ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum)) ”
  &&  (naive_C_Rules.IntArray.undef_full size_p nv)
)

theorem proof_of_feasible_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_return_wit_1
  left
  intro nv kv edges head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data minimum sizes oi components H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hkn:=H12.1
  have hnmax:=H12.2.1
  have hf:=cut_finish nv kv minimum oi components edges parent_data order_data sizes H2 H16
  have hsp:
    ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes)
    |-- ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv) := by
    sep_apply (naive_C_Rules.IntArray.full_to_undef_full size_p nv sizes)
    cancel
  have hp0 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (((0 : Int) ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum)) := by
    constructor <;> intro h
    · omega
    · have hc:=hf.mpr h;omega
  have hp3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_feasible_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (components >= (kv + 1))) (PreH2 : (oi  <  (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi  <  nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes)
|--
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((1 ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (minimum : Int) (sizes : (List Int)) (oi : Int) (components : Int) ,
forall (PreH1 : (components >= (kv + 1))) (PreH2 : (oi  <  (0 : Int))) (PreH3 : (1 <= minimum)) (PreH4 : (minimum <= nv)) (PreH5 : ((-1) <= oi)) (PreH6 : (oi  <  nv)) (PreH7 : ((0 : Int) <= components)) (PreH8 : (components <= ((nv - 1) - oi))) (PreH9 : (((@Zlength Int) (sizes)) = nv)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((0 : Int) <= (Znth j sizes (0 : Int))) ∧ ((Znth j sizes (0 : Int)) <= nv)))) (PreH11 : (((oi >= (0 : Int)) ∧ ((Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) >= (0 : Int))) -> (((Znth (Znth (Znth oi order_data (0 : Int)) parent_data (0 : Int)) sizes (0 : Int)) + (Znth (Znth oi order_data (0 : Int)) sizes (0 : Int))) <= nv))) (PreH12 : (Pre nv kv edges)) (PreH13 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH14 : (RootedOrderModel nv edges parent_data order_data)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH16 : (CutScanState nv kv edges minimum oi components parent_data order_data sizes)) ,
  (naive_C_Rules.IntArray.full size_p nv sizes)
|--
  “ ((1 ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum)) ”
  &&  (naive_C_Rules.IntArray.undef_full size_p nv)
)

theorem proof_of_feasible_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.feasible_return_wit_2
  left
  intro nv kv edges head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data minimum sizes oi components H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hkn:=H12.1
  have hnmax:=H12.2.1
  have hf:=cut_finish nv kv minimum oi components edges parent_data order_data sizes H2 H16
  have hsp:
    ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.full size_p nv sizes)
    |-- ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv) := by
    sep_apply (naive_C_Rules.IntArray.full_to_undef_full size_p nv sizes)
    cancel
  have hp0 : ((0 : Int) <= 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (1 <= 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((1 ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges minimum)) := by
    constructor <;> intro h
    · exact hf.mp H1
    · omega
  have hp3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_safety_wit_38 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) top order_data)
  ** (naive_C_Rules.IntArray.undef_seg order_p top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ ((nv ≠ (INT_MIN)) ∨ ((kv + 1) ≠ (-1))) ” &&
  “ ((kv + 1) ≠ (0 : Int)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) top order_data)
  ** (naive_C_Rules.IntArray.undef_seg order_p top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ ((nv ≠ (INT_MIN)) ∨ ((kv + 1) ≠ (-1))) ” &&
  “ ((kv + 1) ≠ (0 : Int)) ”
)

theorem proof_of_solver_safety_wit_38 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_safety_wit_38 := by
  change canonical_solver_safety_wit_38
  unfold canonical_solver_safety_wit_38
  right
  intro nv kv edges eu_data ev_data eu ev head_p to_p next_p parent_p order_p size_p head_data to_data next_data order_data parent_cells ec top i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hkn:=H14.1
  have hnmax:=H14.2.1
  have hp0 : ((nv ≠ (INT_MIN)) ∨ ((kv + 1) ≠ (-1))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((kv + 1) ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_39 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) top order_data)
  ** (naive_C_Rules.IntArray.undef_seg order_p top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ ((kv + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (kv + 1)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> (1))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (top))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) top order_data)
  ** (naive_C_Rules.IntArray.undef_seg order_p top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ ((kv + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (kv + 1)) ”
)

theorem proof_of_solver_safety_wit_39 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_safety_wit_39 := by
  change canonical_solver_safety_wit_39
  unfold canonical_solver_safety_wit_39
  right
  intro nv kv edges eu_data ev_data eu ev head_p to_p next_p parent_p order_p size_p head_data to_data next_data order_data parent_cells ec top i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hkn:=H14.1
  have hnmax:=H14.2.1
  have hp0 : ((kv + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= (kv + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_43 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
)

theorem proof_of_solver_safety_wit_43 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_safety_wit_43 := by
  change canonical_solver_safety_wit_43
  unfold canonical_solver_safety_wit_43
  right
  intro nv kv edges eu_data ev_data eu ev head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data ec lo hi ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hkn:=H15.1
  have hnmax:=H15.2.1
  have hm:=midpoint_bounds lo hi (by omega) (by omega)
  have hp0 : ((lo + hi) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= (lo + hi)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_45 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
)

theorem proof_of_solver_safety_wit_45 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_safety_wit_45 := by
  change canonical_solver_safety_wit_45
  unfold canonical_solver_safety_wit_45
  right
  intro nv kv edges eu_data ev_data eu ev head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data ec lo hi ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hkn:=H19.1
  have hnmax:=H19.2.1
  have hm:=midpoint_bounds lo hi (by omega) (by omega)
  have hp0 : (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_safety_wit_47 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
|--
  “ (((Z.quot (lo + hi) 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) - 1)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
|--
  “ (((Z.quot (lo + hi) 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) - 1)) ”
)

theorem proof_of_solver_safety_wit_47 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_safety_wit_47 := by
  change canonical_solver_safety_wit_47
  unfold canonical_solver_safety_wit_47
  right
  intro nv kv edges eu_data ev_data eu ev head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data ec lo hi ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hkn:=H19.1
  have hnmax:=H19.2.1
  have hm:=midpoint_bounds lo hi (by omega) (by omega)
  have hp0 : (((Z.quot (lo + hi) 2) - 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((INT_MIN) <= ((Z.quot (lo + hi) 2) - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= kv)) (PreH5 : (kv  <  nv)) (PreH6 : (nv <= 100000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH9 : (Pre nv kv edges)) (PreH10 : (nn = nv)) (PreH11 : (kk = kv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.undef_full retval_3 ((2 * nn) - 2))
  ** (naive_C_Rules.IntArray.undef_full retval_2 ((2 * nn) - 2))
  ** (naive_C_Rules.IntArray.undef_full retval nn)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "kk" ) )) # Int |-> (kk))
  ** (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "k" ) )) # Int |-> (kk))
  ** ((( &( "head" ) )) # Ptr |-> (retval))
  ** ((( &( "to" ) )) # Ptr |-> (retval_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (retval_3))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  EX head_p : Int, EX to_p : Int, EX next_p : Int, EX head_init : (List Int),
  “ (1 <= kv) ” &&
  “ (kv  <  nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (((@Zlength Int) (head_init)) = (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (0 : Int))) -> ((Znth q head_init (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (naive_C_Rules.IntArray.seg head_p (0 : Int) (0 : Int) head_init)
  ** (naive_C_Rules.IntArray.undef_seg head_p (0 : Int) nv)
  ** (naive_C_Rules.IntArray.undef_full to_p ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.undef_full next_p ((2 * nv) - 2))
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (nn : Int) (kk : Int) (eu : Int) (ev : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= kv)) (PreH5 : (kv  <  nv)) (PreH6 : (nv <= 100000)) (PreH7 : (((@Zlength (Int × Int)) (edges)) = (nv - 1))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  ((@Zlength (Int × Int)) (edges)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i edges __default))) <= nv)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i edges __default)))) ∧ (((@Prod.snd Int Int) ((Znth i edges __default))) <= nv))))) (PreH9 : (Pre nv kv edges)) (PreH10 : (nn = nv)) (PreH11 : (kk = kv)) (PreH12 : (((@Zlength Int) (eu_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH13 : (((@Zlength Int) (ev_data)) = ((@Zlength (Int × Int)) (edges)))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth i edges __default))) - 1)) ∧ ((Znth i ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth i edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.undef_full retval_3 ((2 * nn) - 2))
  ** (naive_C_Rules.IntArray.undef_full retval_2 ((2 * nn) - 2))
  ** (naive_C_Rules.IntArray.undef_full retval nn)
  ** (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (0 : Int))) -> ((Znth q (@List.nil Int) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) nv)
  ** (naive_C_Rules.IntArray.undef_full retval_2 ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.undef_full retval_3 ((2 * nv) - 2))
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro nv kv edges eu_data ev_data nn kk eu ev retval retval_2 retval_3 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hkn:=H9.1
  have hnmax:=H9.2.1
  have hsp:
    (naive_C_Rules.IntArray.undef_full retval_3 ((2 * nn) - 2))
  ** (naive_C_Rules.IntArray.undef_full retval_2 ((2 * nn) - 2))
  ** (naive_C_Rules.IntArray.undef_full retval nn)
  ** (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
    |-- (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) nv)
  ** (naive_C_Rules.IntArray.undef_full retval_2 ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.undef_full retval_3 ((2 * nv) - 2)) := by
    rw[H10,H9.2.2.1]
    sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg retval nv)
    cancel
  have hp0 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) := by
    intro j hj
    have hb:=H8 j (by omega)
    have he:=H14 j (by omega)
    omega
  have hp1 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (0 : Int))) -> ((Znth q (@List.nil Int) (0 : Int)) = (-1))) := by
    intro q hq;omega
  have hp2 : (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i  <  nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv  <  nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.seg head_p (0 : Int) (i + 1) (head_init ++ ((-1) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg head_p (i + 1) nv)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (naive_C_Rules.IntArray.undef_full to_p ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.undef_full next_p ((2 * nv) - 2))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX head_init_2 : (List Int),
  “ (1 <= kv) ” &&
  “ (kv  <  nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ (((@Zlength Int) (head_init_2)) = (i + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (i + 1))) -> ((Znth q head_init_2 (0 : Int)) = (-1))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (naive_C_Rules.IntArray.seg head_p_2 (0 : Int) (i + 1) head_init_2)
  ** (naive_C_Rules.IntArray.undef_seg head_p_2 (i + 1) nv)
  ** (naive_C_Rules.IntArray.undef_full to_p_2 ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.undef_full next_p_2 ((2 * nv) - 2))
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i  <  nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv  <  nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (i + 1))) -> ((Znth q (head_init ++ ((-1) :: (@List.nil Int))) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) ((head_init ++ ((-1) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro nv kv edges eu_data ev_data head_init i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have hkn:=H5.1
  have hnmax:=H5.2.1
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (i + 1))) -> ((Znth q (head_init ++ ((-1) :: (@List.nil Int))) (0 : Int)) = (-1))) := by
    intro q hq
    by_cases hqi:q < i
    · rw[nth_app_left head_init [-1] q 0 (by rw[H8];omega)];exact H9 q ⟨hq.1,hqi⟩
    · have he:q=Zlength head_init:=by omega
      rw[he,nth_snoc]
  have hp1 : (((@Zlength Int) ((head_init ++ ((-1) :: (@List.nil Int))))) = (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv  <  nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (naive_C_Rules.IntArray.seg head_p (0 : Int) i head_init)
  ** (naive_C_Rules.IntArray.undef_seg head_p i nv)
  ** (naive_C_Rules.IntArray.undef_full to_p ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.undef_full next_p ((2 * nv) - 2))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX head_data : (List Int), EX to_done : (List Int), EX next_done : (List Int),
  “ (1 <= kv) ” &&
  “ (kv  <  nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (nv - 1)) ” &&
  “ ((0 : Int) = (2 * (0 : Int))) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_done)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (next_done)) = (0 : Int)) ” &&
  “ (AdjacencyBuildState nv edges (0 : Int) head_data to_done next_done) ” &&
  “ (CurrentEdgeFresh edges (0 : Int)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data)
  ** (naive_C_Rules.IntArray.seg to_p_2 (0 : Int) (0 : Int) to_done)
  ** (naive_C_Rules.IntArray.undef_seg to_p_2 (0 : Int) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg next_p_2 (0 : Int) (0 : Int) next_done)
  ** (naive_C_Rules.IntArray.undef_seg next_p_2 (0 : Int) ((2 * nv) - 2))
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_init : (List Int)) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv  <  nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= nv)) (PreH8 : (((@Zlength Int) (head_init)) = i)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  i)) -> ((Znth q head_init (0 : Int)) = (-1)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ (CurrentEdgeFresh edges (0 : Int)) ” &&
  “ (AdjacencyBuildState nv edges (0 : Int) head_init (@List.nil Int) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro nv kv edges eu_data ev_data head_init i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  have hkn:=H5.1
  have hnmax:=H5.2.1
  have hf:=H5.2.2.2.2.2.2.1 0
  have ha:=adjacency_empty nv edges head_init (by omega) (by omega) (by intro u hu;rw[Znth_indep head_init u (-1) 0 (by omega)];apply H9;omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (CurrentEdgeFresh edges (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (AdjacencyBuildState nv edges (0 : Int) head_init (@List.nil Int) (@List.nil Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1)  <  nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv  <  nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.full head_p nv ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) ((ec + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)))))
  ** (naive_C_Rules.IntArray.seg next_p (0 : Int) ((ec + 1) + 1) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) (ec) (head_data)) (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg next_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg to_p (0 : Int) ((ec + 1) + 1) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg to_p ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX head_data_2 : (List Int), EX to_done_2 : (List Int), EX next_done_2 : (List Int),
  “ (1 <= kv) ” &&
  “ (kv  <  nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (nv - 1)) ” &&
  “ (((ec + 1) + 1) = (2 * (i + 1))) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_done_2)) = ((ec + 1) + 1)) ” &&
  “ (((@Zlength Int) (next_done_2)) = ((ec + 1) + 1)) ” &&
  “ (AdjacencyBuildState nv edges (i + 1) head_data_2 to_done_2 next_done_2) ” &&
  “ (CurrentEdgeFresh edges (i + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1)))) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.seg to_p_2 (0 : Int) ((ec + 1) + 1) to_done_2)
  ** (naive_C_Rules.IntArray.undef_seg to_p_2 ((ec + 1) + 1) ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg next_p_2 (0 : Int) ((ec + 1) + 1) next_done_2)
  ** (naive_C_Rules.IntArray.undef_seg next_p_2 ((ec + 1) + 1) ((2 * nv) - 2))
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1)  <  nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv  <  nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ (CurrentEdgeFresh edges (i + 1)) ” &&
  “ (AdjacencyBuildState nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) (((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) ” &&
  “ (((@Zlength Int) (((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))))) = nv) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro nv kv edges eu_data ev_data head_data to_done next_done i ec __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hkn:=H5.1
  have hnmax:=H5.2.1
  have hi:0 ≤ i ∧ i < Zlength edges:=by rw[H5.2.2.1];omega
  have hb:=H14 i (by omega)
  have he:Znth i edges __default=(Znth i eu_data 0+1,Znth i ev_data 0+1):=by apply Prod.ext <;> dsimp only[Prod.fst,Prod.snd] <;> omega
  have hu:0 ≤ Znth i eu_data 0 ∧ Znth i eu_data 0 < nv:=by omega
  have hv:0 ≤ Znth i ev_data 0 ∧ Znth i ev_data 0 < nv:=by omega
  have ha:=adjacency_extend nv i (Znth i eu_data 0) (Znth i ev_data 0) edges head_data to_done next_done __default hi he hu hv H13 H12
  rw[Znth_indep head_data (Znth i eu_data 0) (-1) 0 (by rw[H9];exact hu),Znth_indep (replace_Znth (Znth i eu_data 0) (2*i) head_data) (Znth i ev_data 0) (-1) 0 (by rw[Zlength_replace_Znth,H9];exact hv)] at ha
  have hf:=H5.2.2.2.2.2.2.1 (i+1)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (CurrentEdgeFresh edges (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (AdjacencyBuildState nv edges (i + 1) ((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))) ((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))) ((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int)))) := by
    simpa only[List.append_assoc,List.cons_append,List.nil_append] using ha
  have hp2 : (((@Zlength Int) (((next_done ++ ((Znth (Znth i eu_data (0 : Int)) head_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth (Znth i ev_data (0 : Int)) ((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)) (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (((@Zlength Int) (((to_done ++ ((Znth i ev_data (0 : Int)) :: (@List.nil Int))) ++ ((Znth i eu_data (0 : Int)) :: (@List.nil Int))))) = (((2 * i) + 1) + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (((@Zlength Int) (((@replace_Znth Int) ((Znth i ev_data (0 : Int))) (((2 * i) + 1)) (((@replace_Znth Int) ((Znth i eu_data (0 : Int))) ((2 * i)) (head_data)))))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (parent_before : Int) (order_before : Int) (size_before : Int) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv  <  nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.seg to_p (0 : Int) ec to_done)
  ** (naive_C_Rules.IntArray.undef_seg to_p ec ((2 * nv) - 2))
  ** (naive_C_Rules.IntArray.seg next_p (0 : Int) ec next_done)
  ** (naive_C_Rules.IntArray.undef_seg next_p ec ((2 * nv) - 2))
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX head_data_2 : (List Int), EX to_data : (List Int), EX next_data : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= kv) ” &&
  “ (kv  <  nv) ” &&
  “ (nv <= 100000) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data next_data) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_before))
  ** ((( &( "order" ) )) # Ptr |-> (order_before))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_before))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (head_data : (List Int)) (to_done : (List Int)) (next_done : (List Int)) (i : Int) (ec : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= nv)) (PreH2 : (1 <= kv)) (PreH3 : (kv  <  nv)) (PreH4 : (nv <= 100000)) (PreH5 : (Pre nv kv edges)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (nv - 1))) (PreH8 : (ec = (2 * i))) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (to_done)) = ec)) (PreH11 : (((@Zlength Int) (next_done)) = ec)) (PreH12 : (AdjacencyBuildState nv edges i head_data to_done next_done)) (PreH13 : (CurrentEdgeFresh edges i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  (nv - 1))) -> (((((((0 : Int) <= (Znth j eu_data (0 : Int))) ∧ ((Znth j eu_data (0 : Int))  <  nv)) ∧ ((0 : Int) <= (Znth j ev_data (0 : Int)))) ∧ ((Znth j ev_data (0 : Int))  <  nv)) ∧ ((Znth j eu_data (0 : Int)) = (((@Prod.fst Int Int) ((Znth j edges __default))) - 1))) ∧ ((Znth j ev_data (0 : Int)) = (((@Prod.snd Int Int) ((Znth j edges __default))) - 1))))) ,
  TT && emp 
|--
  “ (AdjacencyModel nv edges head_data to_done next_done) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro nv kv edges eu_data ev_data head_data to_done next_done i ec __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hkn:=H5.1
  have hnmax:=H5.2.1
  have hi:i=nv-1:=by omega
  have ha:=adjacency_complete nv edges head_data to_done next_done H5.2.2.1 (hi ▸ H12)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (AdjacencyModel nv edges head_data to_done next_done) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (__default : (Option Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (FreshSizeCells nv cells)) (PreH3 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH4 : (retval_2 ≠ (0 : Int))) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= kv)) (PreH8 : (kv  <  nv)) (PreH9 : (nv <= 100000)) (PreH10 : (Pre nv kv edges)) (PreH11 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> ((-1)))
  ** (naive_C_Rules.IntArray.undef_seg retval 1 nv)
  ** (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (naive_C_Rules.IntArray.undef_seg retval_2 1 nv)
  ** (naive_C_Rules.IntArray.mixed_full retval_3 nv cells)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (retval))
  ** ((( &( "order" ) )) # Ptr |-> (retval_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (retval_3))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p : Int, EX order_p : Int, EX size_p : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data : (List Int), EX parent_cells : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= nv) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = 1) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  1)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalEntryState nv edges (0 : Int) order_data parent_cells) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) 1 order_data)
  ** (naive_C_Rules.IntArray.undef_seg order_p 1 nv)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (ec : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (cells : (List (Option Int))) ,
forall (__default : (Option Int)),
forall (PreH1 : ((0 : Int) <= INT_MAX)) (PreH2 : ((-1) <= INT_MAX)) (PreH3 : ((0 : Int) >= INT_MIN)) (PreH4 : ((-1) >= INT_MIN)) (PreH5 : (retval_3 ≠ (0 : Int))) (PreH6 : (FreshSizeCells nv cells)) (PreH7 : (((@Zlength (Option Int)) (cells)) = nv)) (PreH8 : (retval_2 ≠ (0 : Int))) (PreH9 : (retval ≠ (0 : Int))) (PreH10 : (ec = ((2 * nv) - 2))) (PreH11 : (1 <= kv)) (PreH12 : (kv  <  nv)) (PreH13 : (nv <= 100000)) (PreH14 : (Pre nv kv edges)) (PreH15 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH16 : (((@Zlength Int) (head_data)) = nv)) (PreH17 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> ((-1)))
  ** (naive_C_Rules.IntArray.undef_seg retval 1 nv)
  ** (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
  ** (naive_C_Rules.IntArray.mixed_full retval_3 nv cells)
|--
  EX order_data : (List Int), EX parent_cells : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= nv) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data)) = 1) ” &&
  “ (((@Zlength (Option Int)) (parent_cells)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  1)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (TraversalEntryState nv edges (0 : Int) order_data parent_cells) ”
  &&  (naive_C_Rules.IntArray.mixed_full retval nv parent_cells)
  ** (naive_C_Rules.IntArray.seg retval_2 (0 : Int) 1 order_data)
  ** (naive_C_Rules.IntArray.undef_full retval_3 nv)
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_6
  right
  intro nv kv edges head_data to_data next_data ec retval retval_2 retval_3 cells __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hkn:=H14.1
  have hnmax:=H14.2.1
  have ht:=root_traversal_entry nv kv edges H14
  have hp_len:=ht.1.1
  have hcut:=H14.2.2.2.2.2.1
  have hsp:
    (((retval + ((0 : Int) * sizeof(INT)))) # Int |-> ((-1)))
  ** (naive_C_Rules.IntArray.undef_seg retval 1 nv)
  ** (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> ((0 : Int)))
    |-- (naive_C_Rules.IntArray.mixed_full retval nv ((some (-1)::List.replicate (nv-1).toNat none)))
  ** (naive_C_Rules.IntArray.seg retval_2 (0 : Int) 1 (([0]:List Int)))
 := by
    simp only[Int.zero_mul,Int.add_zero]
    sep_apply (initial_parent retval nv)
    sep_apply (int_single_zero retval_2 0)
    simp only[Int.zero_mul,Int.add_zero]
    cancel
  have hp0 : (ec = ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (1 <= 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((0 : Int) <= 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (((@Zlength Int) (head_data)) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : (((@Zlength Int) ((([0]:List Int)))) = 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (((@Zlength (Option Int)) (((some (-1)::List.replicate (nv-1).toNat none)))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  1)) -> ((((0 : Int) <= (Znth q (([0]:List Int)) (0 : Int))) ∧ ((Znth q (([0]:List Int)) (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q (([0]:List Int)) (0 : Int)) ((some (-1)::List.replicate (nv-1).toNat none)) __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv)))) := by
    intro q hq
    exact traversal_vertex_bounds_default nv 0 edges [0] _ ht.1 q hq __default
  have hp11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2)))) := by
    exact adjacency_bounds nv edges head_data to_data next_data H15
  have hp12 : (Pre nv kv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (TreeAttachmentCut edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp14 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp15 : (TraversalEntryState nv edges (0 : Int) (([0]:List Int)) ((some (-1)::List.replicate (nv-1).toNat none))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨([0]:List Int),(some (-1)::List.replicate (nv-1).toNat none),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i  <  top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  (naive_C_Rules.IntArray.seg order_p (0 : Int) top order_data)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.undef_seg order_p top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data_2 : (List Int), EX parent_cells_2 : (List (Option Int)), EX parent_v : Int,
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i  <  top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= (Znth (i - (0 : Int)) order_data (0 : Int))) ” &&
  “ ((Znth (i - (0 : Int)) order_data (0 : Int))  <  nv) ” &&
  “ ((Znth (i - (0 : Int)) order_data (0 : Int)) = (Znth i order_data_2 (0 : Int))) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v  <  nv) ” &&
  “ ((Znth (Znth (i - (0 : Int)) order_data (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (parent_v))) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data_2)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells_2)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data_2 (0 : Int))) ∧ ((Znth q order_data_2 (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data_2 (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalEntryState nv edges i order_data_2 parent_cells_2) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (((parent_p_2 + ((Znth (i - (0 : Int)) order_data (0 : Int)) * sizeof(INT)))) # Int |-> (parent_v))
  ** (naive_C_Rules.IntArray.mixed_missing_i parent_p_2 (Znth (i - (0 : Int)) order_data (0 : Int)) (0 : Int) nv parent_cells_2)
  ** (naive_C_Rules.IntArray.seg order_p_2 (0 : Int) top order_data_2)
  ** (naive_C_Rules.IntArray.undef_seg order_p_2 top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i  <  top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  TT && emp 
|--
  EX v1 : Int,
  “ ((Znth (Znth (i - (0 : Int)) order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (v1))) ” &&
  “ ((0 : Int) <= (Znth (i - (0 : Int)) order_data (0 : Int))) ” &&
  “ ((Znth (i - (0 : Int)) order_data (0 : Int))  <  ((@Zlength Int) (head_data))) ” &&
  “ ((Znth (i - (0 : Int)) order_data (0 : Int)) = (Znth i order_data (0 : Int))) ” &&
  “ ((-1) <= v1) ” &&
  “ (v1  <  ((@Zlength Int) (head_data))) ” &&
  “ ((Znth (Znth (i - (0 : Int)) order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (v1))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro nv kv edges head_data to_data next_data order_data parent_cells ec top i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hkn:=H14.1
  have hnmax:=H14.2.1
  obtain ⟨hv,pv,⟨hcell,hp0⟩,hp1⟩:=H12 i (by omega)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : ((Znth (Znth (i - (0 : Int)) order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) ((pv)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((0 : Int) <= (Znth (i - (0 : Int)) order_data (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((Znth (i - (0 : Int)) order_data (0 : Int))  <  ((@Zlength Int) (head_data))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((Znth (i - (0 : Int)) order_data (0 : Int)) = (Znth i order_data (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : ((-1) <= (pv)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((pv)  <  ((@Zlength Int) (head_data))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : ((Znth (Znth (i - (0 : Int)) order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) ((pv)))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨pv,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i  <  top)) (PreH4 : (1 <= top)) (PreH5 : (top <= nv)) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v  <  nv)) (PreH8 : (v = (Znth i order_data (0 : Int)))) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v  <  nv)) (PreH11 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (order_data)) = top)) (PreH16 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH19 : (Pre nv kv edges)) (PreH20 : (TreeAttachmentCut edges)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH22 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) top order_data)
  ** (naive_C_Rules.IntArray.undef_seg order_p top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data_2 : (List Int), EX parent_cells_2 : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i  <  top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v  <  nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v  <  nv) ” &&
  “ (v = (Znth i order_data_2 (0 : Int))) ” &&
  “ ((Znth v parent_cells_2 __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= (Znth v head_data (0 : Int))) ” &&
  “ ((Znth v head_data (0 : Int))  <  ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data_2)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells_2)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data_2 (0 : Int))) ∧ ((Znth q order_data_2 (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data_2 (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalAdjState nv edges i order_data_2 parent_cells_2 head_data_2 to_data_2 next_data_2 v parent_v (Znth v head_data (0 : Int))) ” &&
  “ ((((Znth v head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth v head_data (0 : Int)) to_data_2 (0 : Int)) ≠ parent_v)) -> (top  <  nv)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.mixed_full parent_p_2 nv parent_cells_2)
  ** (naive_C_Rules.IntArray.seg order_p_2 (0 : Int) top order_data_2)
  ** (naive_C_Rules.IntArray.undef_seg order_p_2 top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i  <  top)) (PreH4 : (1 <= top)) (PreH5 : (top <= nv)) (PreH6 : ((0 : Int) <= v)) (PreH7 : (v  <  nv)) (PreH8 : (v = (Znth i order_data (0 : Int)))) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v  <  nv)) (PreH11 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH12 : (((@Zlength Int) (head_data)) = nv)) (PreH13 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH14 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (order_data)) = top)) (PreH16 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH19 : (Pre nv kv edges)) (PreH20 : (TreeAttachmentCut edges)) (PreH21 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH22 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  TT && emp 
|--
  “ ((((Znth v head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth v head_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> (top  <  nv)) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v (Znth v head_data (0 : Int))) ” &&
  “ ((Znth v head_data (0 : Int))  <  ((2 * nv) - 2)) ” &&
  “ ((-1) <= (Znth v head_data (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro nv kv edges head_data to_data next_data order_data parent_cells parent_v ec i top v __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have hkn:=H19.1
  have hnmax:=H19.2.1
  have ht:=traversal_adj_enter nv kv i v parent_v edges order_data parent_cells head_data to_data next_data H19 H21 H22 (by omega) H8 (by rw[Znth_indep parent_cells v none __default (by omega)];exact H11)
  have hd:=Znth_indep head_data v (-1) 0 (by omega)
  rw[hd] at ht
  have hb:=ht.2.1
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : ((((Znth v head_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth v head_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> (top  <  nv)) := by
    intro h
    have hl:=(ht.2.2.2.2.2.2.2.2.1 h.1 h.2).2
    omega
  have hp1 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v (Znth v head_data (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((Znth v head_data (0 : Int))  <  ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((-1) <= (Znth v head_data (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (e = (-1))) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i  <  top)) (PreH5 : (1 <= top)) (PreH6 : (top <= nv)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v  <  nv)) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v  <  nv)) (PreH11 : (v = (Znth i order_data (0 : Int)))) (PreH12 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH13 : ((-1) <= e)) (PreH14 : (e  <  ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (head_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (order_data)) = top)) (PreH19 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH22 : (Pre nv kv edges)) (PreH23 : (TreeAttachmentCut edges)) (PreH24 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH25 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH26 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top  <  nv))) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) top order_data)
  ** (naive_C_Rules.IntArray.undef_seg order_p top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data_2 : (List Int), EX parent_cells_2 : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= top) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data_2)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells_2)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data_2 (0 : Int))) ∧ ((Znth q order_data_2 (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data_2 (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalEntryState nv edges (i + 1) order_data_2 parent_cells_2) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.mixed_full parent_p_2 nv parent_cells_2)
  ** (naive_C_Rules.IntArray.seg order_p_2 (0 : Int) top order_data_2)
  ** (naive_C_Rules.IntArray.undef_seg order_p_2 top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (e = (-1))) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i  <  top)) (PreH5 : (1 <= top)) (PreH6 : (top <= nv)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v  <  nv)) (PreH9 : ((-1) <= parent_v)) (PreH10 : (parent_v  <  nv)) (PreH11 : (v = (Znth i order_data (0 : Int)))) (PreH12 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH13 : ((-1) <= e)) (PreH14 : (e  <  ((2 * nv) - 2))) (PreH15 : (((@Zlength Int) (head_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (order_data)) = top)) (PreH19 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH22 : (Pre nv kv edges)) (PreH23 : (TreeAttachmentCut edges)) (PreH24 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH25 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH26 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top  <  nv))) ,
  TT && emp 
|--
  “ (TraversalEntryState nv edges (i + 1) order_data parent_cells) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  right
  intro nv kv edges head_data to_data next_data order_data parent_cells parent_v ec i top v e __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  have hkn:=H22.1
  have hnmax:=H22.2.1
  have ht:=traversal_finish_entry nv i v parent_v edges order_data parent_cells head_data to_data next_data (by omega) H11 (H1 ▸ H25)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (TraversalEntryState nv edges (i + 1) order_data parent_cells) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_11_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top  <  nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i  <  top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v  <  nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v  <  nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e  <  ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top  <  nv))) ,
  (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) (top + 1) (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg order_p (top + 1) nv)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.mixed_full parent_p nv ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data_2 : (List Int), EX parent_cells_2 : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i  <  (top + 1)) ” &&
  “ (1 <= (top + 1)) ” &&
  “ ((top + 1) <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v  <  nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v  <  nv) ” &&
  “ (v = (Znth i order_data_2 (0 : Int))) ” &&
  “ ((Znth v parent_cells_2 __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= (Znth e next_data (0 : Int))) ” &&
  “ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data_2)) = (top + 1)) ” &&
  “ (((@Zlength (Option Int)) (parent_cells_2)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (top + 1))) -> ((((0 : Int) <= (Znth q order_data_2 (0 : Int))) ∧ ((Znth q order_data_2 (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data_2 (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalAdjState nv edges i order_data_2 parent_cells_2 head_data_2 to_data_2 next_data_2 v parent_v (Znth e next_data (0 : Int))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data_2 (0 : Int)) ≠ parent_v)) -> ((top + 1)  <  nv)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.mixed_full parent_p_2 nv parent_cells_2)
  ** (naive_C_Rules.IntArray.seg order_p_2 (0 : Int) (top + 1) order_data_2)
  ** (naive_C_Rules.IntArray.undef_seg order_p_2 (top + 1) nv)
  ** (naive_C_Rules.IntArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (top  <  nv)) (PreH2 : (e <= INT_MAX)) (PreH3 : (parent_v <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (ec <= INT_MAX)) (PreH7 : (kv <= INT_MAX)) (PreH8 : (nv <= INT_MAX)) (PreH9 : (e >= INT_MIN)) (PreH10 : (parent_v >= INT_MIN)) (PreH11 : (v >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (ec >= INT_MIN)) (PreH14 : (kv >= INT_MIN)) (PreH15 : (nv >= INT_MIN)) (PreH16 : ((Znth e to_data (0 : Int)) ≠ parent_v)) (PreH17 : (e ≠ (-1))) (PreH18 : (ec = ((2 * nv) - 2))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i  <  top)) (PreH21 : (1 <= top)) (PreH22 : (top <= nv)) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v  <  nv)) (PreH25 : ((-1) <= parent_v)) (PreH26 : (parent_v  <  nv)) (PreH27 : (v = (Znth i order_data (0 : Int)))) (PreH28 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH29 : ((-1) <= e)) (PreH30 : (e  <  ((2 * nv) - 2))) (PreH31 : (((@Zlength Int) (head_data)) = nv)) (PreH32 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH33 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH34 : (((@Zlength Int) (order_data)) = top)) (PreH35 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH36 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH37 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH38 : (Pre nv kv edges)) (PreH39 : (TreeAttachmentCut edges)) (PreH40 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH41 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH42 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top  <  nv))) ,
  TT && emp 
|--
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> ((top + 1)  <  nv)) ” &&
  “ (TraversalAdjState nv edges i (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) head_data to_data next_data v parent_v (Znth e next_data (0 : Int))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (top + 1))) -> ((((0 : Int) <= (Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int)) ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv)))) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))) = nv) ” &&
  “ (((@Zlength Int) ((order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))) = (top + 1)) ” &&
  “ ((Znth v ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) __default) = ((@Option.some Int) (parent_v))) ” &&
  “ (v = (Znth i (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_11_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_11_1 := by
  change canonical_solver_entail_wit_11_1
  unfold canonical_solver_entail_wit_11_1
  right
  intro nv kv edges head_data to_data next_data order_data parent_cells parent_v ec i top v e __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42
  have hkn:=H38.1
  have hnmax:=H38.2.1
  have hd:=Znth_indep next_data e (-1) 0 (by have hb:=H41.2.1;have hl:=H40.2.2.1;omega)
  have ht:=traversal_append_advance nv kv i v parent_v e edges order_data parent_cells head_data to_data next_data H38 H39 H40 (by omega) H27 (by assumption) (by assumption) H41
  rw[hd] at ht
  have hpl:=ht.1.1
  have hparent:=ht.2.2.2.1
  rw[Znth_indep (replace_Znth (Znth e to_data 0) (some v) parent_cells) v none __default (by rw[hpl];exact ⟨H23,H24⟩)] at hparent
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> ((top + 1)  <  nv)) := by
    intro h
    have hl:=(ht.2.2.2.2.2.2.2.2.1 h.1 h.2).2
    simp only[Zlength_app,Zlength_cons,Zlength_nil] at hl
    omega
  have hp1 : (TraversalAdjState nv edges i (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) head_data to_data next_data v parent_v (Znth e next_data (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  (top + 1))) -> ((((0 : Int) <= (Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int)) ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv)))) := by
    intro q hq
    apply traversal_vertex_bounds_default nv i edges _ _ ht.1 q _ __default
    simp only[Zlength_app,Zlength_cons,Zlength_nil];omega
  have hp3 : (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (((@Zlength Int) ((order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))))) = (top + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : ((Znth v ((@replace_Znth (Option Int)) ((Znth e to_data (0 : Int))) (((@Option.some Int) (v))) (parent_cells)) __default) = ((@Option.some Int) (parent_v))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (v = (Znth i (order_data ++ ((Znth e to_data (0 : Int)) :: (@List.nil Int))) (0 : Int))) := by
    rw[nth_app_left order_data _ i 0 (by omega)];exact H27
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_11_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth e to_data (0 : Int)) = parent_v)) (PreH2 : (e ≠ (-1))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i  <  top)) (PreH6 : (1 <= top)) (PreH7 : (top <= nv)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v  <  nv)) (PreH10 : ((-1) <= parent_v)) (PreH11 : (parent_v  <  nv)) (PreH12 : (v = (Znth i order_data (0 : Int)))) (PreH13 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH14 : ((-1) <= e)) (PreH15 : (e  <  ((2 * nv) - 2))) (PreH16 : (((@Zlength Int) (head_data)) = nv)) (PreH17 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH19 : (((@Zlength Int) (order_data)) = top)) (PreH20 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH23 : (Pre nv kv edges)) (PreH24 : (TreeAttachmentCut edges)) (PreH25 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH26 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH27 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top  <  nv))) ,
  (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) top order_data)
  ** (naive_C_Rules.IntArray.undef_seg order_p top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX order_data_2 : (List Int), EX parent_cells_2 : (List (Option Int)),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i  <  top) ” &&
  “ (1 <= top) ” &&
  “ (top <= nv) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v  <  nv) ” &&
  “ ((-1) <= parent_v) ” &&
  “ (parent_v  <  nv) ” &&
  “ (v = (Znth i order_data_2 (0 : Int))) ” &&
  “ ((Znth v parent_cells_2 __default) = ((@Option.some Int) (parent_v))) ” &&
  “ ((-1) <= (Znth e next_data (0 : Int))) ” &&
  “ ((Znth e next_data (0 : Int))  <  ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (order_data_2)) = top) ” &&
  “ (((@Zlength (Option Int)) (parent_cells_2)) = nv) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data_2 (0 : Int))) ∧ ((Znth q order_data_2 (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data_2 (0 : Int)) parent_cells_2 __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv)))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data_2 (0 : Int))) ∧ ((Znth q to_data_2 (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data_2 (0 : Int)))) ∧ ((Znth q next_data_2 (0 : Int))  <  ((2 * nv) - 2)))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (TreeAttachmentCut edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (TraversalAdjState nv edges i order_data_2 parent_cells_2 head_data_2 to_data_2 next_data_2 v parent_v (Znth e next_data (0 : Int))) ” &&
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data_2 (0 : Int)) ≠ parent_v)) -> (top  <  nv)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.mixed_full parent_p_2 nv parent_cells_2)
  ** (naive_C_Rules.IntArray.seg order_p_2 (0 : Int) top order_data_2)
  ** (naive_C_Rules.IntArray.undef_seg order_p_2 top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (parent_v : Int) (ec : Int) (i : Int) (top : Int) (v : Int) (e : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : ((Znth e to_data (0 : Int)) = parent_v)) (PreH2 : (e ≠ (-1))) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i  <  top)) (PreH6 : (1 <= top)) (PreH7 : (top <= nv)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v  <  nv)) (PreH10 : ((-1) <= parent_v)) (PreH11 : (parent_v  <  nv)) (PreH12 : (v = (Znth i order_data (0 : Int)))) (PreH13 : ((Znth v parent_cells __default) = ((@Option.some Int) (parent_v)))) (PreH14 : ((-1) <= e)) (PreH15 : (e  <  ((2 * nv) - 2))) (PreH16 : (((@Zlength Int) (head_data)) = nv)) (PreH17 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH18 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH19 : (((@Zlength Int) (order_data)) = top)) (PreH20 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH23 : (Pre nv kv edges)) (PreH24 : (TreeAttachmentCut edges)) (PreH25 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH26 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v e)) (PreH27 : (((e ≠ (-1)) ∧ ((Znth e to_data (0 : Int)) ≠ parent_v)) -> (top  <  nv))) ,
  TT && emp 
|--
  “ ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> (top  <  nv)) ” &&
  “ (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v (Znth e next_data (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_11_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_11_2 := by
  change canonical_solver_entail_wit_11_2
  unfold canonical_solver_entail_wit_11_2
  right
  intro nv kv edges head_data to_data next_data order_data parent_cells parent_v ec i top v e __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
  have hkn:=H23.1
  have hnmax:=H23.2.1
  have hd:=Znth_indep next_data e (-1) 0 (by have hb:=H26.2.1;have hl:=H25.2.2.1;omega)
  have ht:=traversal_advance_parent nv kv i v parent_v e edges order_data parent_cells head_data to_data next_data H23 H25 (by omega) H12 (by assumption) (by assumption) H26
  rw[hd] at ht
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : ((((Znth e next_data (0 : Int)) ≠ (-1)) ∧ ((Znth (Znth e next_data (0 : Int)) to_data (0 : Int)) ≠ parent_v)) -> (top  <  nv)) := by
    intro h
    have hl:=(ht.2.2.2.2.2.2.2.2.1 h.1 h.2).2
    simp only[Zlength_app,Zlength_cons,Zlength_nil] at hl
    omega
  have hp1 : (TraversalAdjState nv edges i order_data parent_cells head_data to_data next_data v parent_v (Znth e next_data (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  ((( &( "top" ) )) # Int |-> (top))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) top order_data)
  ** (naive_C_Rules.IntArray.undef_seg order_p top nv)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX parent_data : (List Int), EX order_data_2 : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= kv) ” &&
  “ (kv  <  nv) ” &&
  “ (nv <= 100000) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data_2 (0 : Int))) ∧ ((Znth j order_data_2 (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (RootedOrderModel nv edges parent_data order_data_2) ” &&
  “ (SearchState nv kv edges 1 (Z.quot nv (kv + 1)) 1) ”
  &&  ((( &( "top" ) )) # Int |-> (nv))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full parent_p_2 nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p_2 nv order_data_2)
  ** (naive_C_Rules.IntArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (parent_p : Int) (order_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (order_data : (List Int)) (parent_cells : (List (Option Int))) (ec : Int) (top : Int) (i : Int) ,
forall (__default : (Option Int)),
forall (PreH1 : (i >= top)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= top)) (PreH4 : (top <= nv)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= top)) (PreH7 : (((@Zlength Int) (head_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : (((@Zlength Int) (order_data)) = top)) (PreH11 : (((@Zlength (Option Int)) (parent_cells)) = nv)) (PreH12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  top)) -> ((((0 : Int) <= (Znth q order_data (0 : Int))) ∧ ((Znth q order_data (0 : Int))  <  nv)) ∧ exists (pv : Int), ((((Znth (Znth q order_data (0 : Int)) parent_cells __default) = ((@Option.some Int) (pv))) ∧ ((-1) <= pv)) ∧ (pv  <  nv))))) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  ((2 * nv) - 2))) -> (((((0 : Int) <= (Znth q to_data (0 : Int))) ∧ ((Znth q to_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth q next_data (0 : Int)))) ∧ ((Znth q next_data (0 : Int))  <  ((2 * nv) - 2))))) (PreH14 : (Pre nv kv edges)) (PreH15 : (TreeAttachmentCut edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (TraversalEntryState nv edges i order_data parent_cells)) ,
  (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) top order_data)
  ** (naive_C_Rules.IntArray.undef_seg order_p top nv)
|--
  EX parent_data : (List Int), EX order_data_2 : (List Int),
  “ (top = nv) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= kv) ” &&
  “ (kv  <  nv) ” &&
  “ (nv <= 100000) ” &&
  “ (((@Zlength Int) (head_data)) = nv) ” &&
  “ (((@Zlength Int) (parent_data)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data_2 (0 : Int))) ∧ ((Znth j order_data_2 (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data to_data next_data) ” &&
  “ (RootedOrderModel nv edges parent_data order_data_2) ” &&
  “ (SearchState nv kv edges 1 (Z.quot nv (kv + 1)) 1) ”
  &&  (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data_2)
)

theorem proof_of_solver_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_12 := by
  change canonical_solver_entail_wit_12
  unfold canonical_solver_entail_wit_12
  right
  intro nv kv edges parent_p order_p head_data to_data next_data order_data parent_cells ec top i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hkn:=H14.1
  have hnmax:=H14.2.1
  obtain ⟨parents,hol,hcells,hr,hb⟩:=traversal_complete_rooted_order nv kv i edges order_data parent_cells H14 (by omega) H17.1
  have hpl:=hr.2.1
  have hsearch:=search_initial nv kv edges H14
  have htop:top=nv:=by omega
  have hsp:
    (naive_C_Rules.IntArray.mixed_full parent_p nv parent_cells)
  ** (naive_C_Rules.IntArray.seg order_p (0 : Int) top order_data)
  ** (naive_C_Rules.IntArray.undef_seg order_p top nv)
    |-- (naive_C_Rules.IntArray.full parent_p nv (parents))
  ** (naive_C_Rules.IntArray.full order_p nv (order_data)) := by
    rw[hcells,htop,empty_undef_seg order_p nv]
    sep_apply (naive_C_Rules.IntArray.mixed_full_to_full parent_p nv parents)
    sep_apply (naive_C_Rules.IntArray.seg_to_full order_p 0 nv order_data)
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    cancel
  have hp0 : (top = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (ec = ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= kv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (kv  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (nv <= 100000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (((@Zlength Int) (head_data)) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp6 : (((@Zlength Int) ((parents))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp7 : (((@Zlength Int) ((order_data))) = nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j (order_data) (0 : Int))) ∧ ((Znth j (order_data) (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j (parents) (0 : Int)))) ∧ ((Znth j (parents) (0 : Int))  <  nv))) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp11 : (Pre nv kv edges) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp12 : (AdjacencyModel nv edges head_data to_data next_data) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp13 : (RootedOrderModel nv edges (parents) (order_data)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp14 : (SearchState nv kv edges 1 (Z.quot nv (kv + 1)) 1) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨parents,order_data,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (ans : Int) (hi : Int) (lo : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= kv)) (PreH3 : (kv  <  nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength Int) (head_data)) = nv)) (PreH6 : (((@Zlength Int) (parent_data)) = nv)) (PreH7 : (((@Zlength Int) (order_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : (SearchState nv kv edges lo hi ans)) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX parent_data_2 : (List Int), EX order_data_2 : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= nv) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= nv) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (parent_data_2)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data_2 (0 : Int))) ∧ ((Znth j order_data_2 (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data_2 (0 : Int)))) ∧ ((Znth j parent_data_2 (0 : Int))  <  nv))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (RootedOrderModel nv edges parent_data_2 order_data_2) ” &&
  “ (SearchState nv kv edges lo hi ans) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full parent_p_2 nv parent_data_2)
  ** (naive_C_Rules.IntArray.full order_p_2 nv order_data_2)
  ** (naive_C_Rules.IntArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (ans : Int) (hi : Int) (lo : Int) ,
forall (PreH1 : (ec = ((2 * nv) - 2))) (PreH2 : (1 <= kv)) (PreH3 : (kv  <  nv)) (PreH4 : (nv <= 100000)) (PreH5 : (((@Zlength Int) (head_data)) = nv)) (PreH6 : (((@Zlength Int) (parent_data)) = nv)) (PreH7 : (((@Zlength Int) (order_data)) = nv)) (PreH8 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH9 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH11 : (Pre nv kv edges)) (PreH12 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH13 : (RootedOrderModel nv edges parent_data order_data)) (PreH14 : (SearchState nv kv edges lo hi ans)) ,
  TT && emp 
|--
  “ (ans <= nv) ” &&
  “ (1 <= ans) ” &&
  “ (hi <= nv) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ (1 <= lo) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_13 := by
  change canonical_solver_entail_wit_13
  unfold canonical_solver_entail_wit_13
  right
  intro nv kv edges head_data to_data next_data parent_data order_data ec ans hi lo H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hkn:=H11.1
  have hnmax:=H11.2.1
  have hl:=H14.1
  have hh:=H14.2.1
  have hb:=H14.2.2.1
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (ans <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (1 <= ans) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (hi <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : ((0 : Int) <= hi) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (lo <= (nv + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp5 : (1 <= lo) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_14_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX parent_data_2 : (List Int), EX order_data_2 : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= ((Z.quot (lo + hi) 2) + 1)) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= nv) ” &&
  “ (1 <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= nv) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (parent_data_2)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data_2 (0 : Int))) ∧ ((Znth j order_data_2 (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data_2 (0 : Int)))) ∧ ((Znth j parent_data_2 (0 : Int))  <  nv))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (RootedOrderModel nv edges parent_data_2 order_data_2) ” &&
  “ (SearchState nv kv edges ((Z.quot (lo + hi) 2) + 1) hi (Z.quot (lo + hi) 2)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full parent_p_2 nv parent_data_2)
  ** (naive_C_Rules.IntArray.full order_p_2 nv order_data_2)
  ** (naive_C_Rules.IntArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (SearchState nv kv edges ((Z.quot (lo + hi) 2) + 1) hi (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= nv) ” &&
  “ (1 <= (Z.quot (lo + hi) 2)) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= (nv + 1)) ” &&
  “ (1 <= ((Z.quot (lo + hi) 2) + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_14_1 := by
  change canonical_solver_entail_wit_14_1
  unfold canonical_solver_entail_wit_14_1
  right
  intro nv kv edges head_data to_data next_data parent_data order_data ec lo hi ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hkn:=H19.1
  have hnmax:=H19.2.1
  have hm:=midpoint_bounds lo hi (by omega) H5
  have hnew:=search_feasible nv kv lo hi ans _ edges H22 hm (H3.mp H23)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (SearchState nv kv edges ((Z.quot (lo + hi) 2) + 1) hi (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((Z.quot (lo + hi) 2) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (((Z.quot (lo + hi) 2) + 1) <= (nv + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (1 <= ((Z.quot (lo + hi) 2) + 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_14_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX parent_data_2 : (List Int), EX order_data_2 : (List Int),
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= ((Z.quot (lo + hi) 2) - 1)) ” &&
  “ (((Z.quot (lo + hi) 2) - 1) <= nv) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= nv) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (parent_data_2)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data_2 (0 : Int))) ∧ ((Znth j order_data_2 (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data_2 (0 : Int)))) ∧ ((Znth j parent_data_2 (0 : Int))  <  nv))) ” &&
  “ (Pre nv kv edges) ” &&
  “ (AdjacencyModel nv edges head_data_2 to_data_2 next_data_2) ” &&
  “ (RootedOrderModel nv edges parent_data_2 order_data_2) ” &&
  “ (SearchState nv kv edges lo ((Z.quot (lo + hi) 2) - 1) ans) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full parent_p_2 nv parent_data_2)
  ** (naive_C_Rules.IntArray.full order_p_2 nv order_data_2)
  ** (naive_C_Rules.IntArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (ThresholdFeasible nv kv edges (Z.quot (lo + hi) 2)))) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH5 : (lo <= hi)) (PreH6 : (ec = ((2 * nv) - 2))) (PreH7 : (1 <= lo)) (PreH8 : (lo <= (nv + 1))) (PreH9 : ((0 : Int) <= hi)) (PreH10 : (hi <= nv)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= nv)) (PreH13 : (((@Zlength Int) (head_data)) = nv)) (PreH14 : (((@Zlength Int) (parent_data)) = nv)) (PreH15 : (((@Zlength Int) (order_data)) = nv)) (PreH16 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH17 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH19 : (Pre nv kv edges)) (PreH20 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH21 : (RootedOrderModel nv edges parent_data order_data)) (PreH22 : (SearchState nv kv edges lo hi ans)) (PreH23 : (retval = (0 : Int))) ,
  TT && emp 
|--
  “ (SearchState nv kv edges lo ((Z.quot (lo + hi) 2) - 1) ans) ” &&
  “ (((Z.quot (lo + hi) 2) - 1) <= nv) ” &&
  “ ((0 : Int) <= ((Z.quot (lo + hi) 2) - 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_14_2 := by
  change canonical_solver_entail_wit_14_2
  unfold canonical_solver_entail_wit_14_2
  right
  intro nv kv edges head_data to_data next_data parent_data order_data ec lo hi ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hkn:=H19.1
  have hnmax:=H19.2.1
  have hm:=midpoint_bounds lo hi (by omega) H5
  have hnew:=search_infeasible nv kv lo hi ans _ edges H22 hm (by intro h;have hr:=H3.mpr h;exact hr H23)
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : (SearchState nv kv edges lo ((Z.quot (lo + hi) 2) - 1) ans) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : (((Z.quot (lo + hi) 2) - 1) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : ((0 : Int) <= ((Z.quot (lo + hi) 2) - 1)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_15 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  EX head_p_2 : Int, EX to_p_2 : Int, EX next_p_2 : Int, EX parent_p_2 : Int, EX order_p_2 : Int, EX size_p_2 : Int, EX head_data_2 : (List Int), EX to_data_2 : (List Int), EX next_data_2 : (List Int), EX parent_data_2 : (List Int), EX order_data_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ” &&
  “ (Pre nv kv edges) ” &&
  “ (ec = ((2 * nv) - 2)) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (nv + 1)) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi  <  lo) ” &&
  “ (hi <= nv) ” &&
  “ (((@Zlength Int) (head_data_2)) = nv) ” &&
  “ (((@Zlength Int) (parent_data_2)) = nv) ” &&
  “ (((@Zlength Int) (order_data_2)) = nv) ” &&
  “ (((@Zlength Int) (to_data_2)) = ((2 * nv) - 2)) ” &&
  “ (((@Zlength Int) (next_data_2)) = ((2 * nv) - 2)) ”
  &&  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p_2))
  ** ((( &( "to" ) )) # Ptr |-> (to_p_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p_2))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p_2))
  ** ((( &( "order" ) )) # Ptr |-> (order_p_2))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p_2))
  ** (naive_C_Rules.IntArray.full head_p_2 nv head_data_2)
  ** (naive_C_Rules.IntArray.full to_p_2 ((2 * nv) - 2) to_data_2)
  ** (naive_C_Rules.IntArray.full next_p_2 ((2 * nv) - 2) next_data_2)
  ** (naive_C_Rules.IntArray.full parent_p_2 nv parent_data_2)
  ** (naive_C_Rules.IntArray.full order_p_2 nv order_data_2)
  ** (naive_C_Rules.IntArray.undef_full size_p_2 nv)
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j  <  nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int))  <  nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int))  <  nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_15 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_entail_wit_15 := by
  change canonical_solver_entail_wit_15
  unfold canonical_solver_entail_wit_15
  right
  intro nv kv edges head_data to_data next_data parent_data order_data ec lo hi ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hkn:=H15.1
  have hnmax:=H15.2.1
  have hspec:=search_finish nv kv lo hi ans edges H18 H1
  have hsp:
    TT && emp
    |-- emp := by
    exact fun _ h=>h.2
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (values : (List Int)) (values_2 : (List Int)) (values_3 : (List Int)) (values_4 : (List Int)) (values_5 : (List Int)) (ptr : Int) (ptr_2 : Int) (ptr_3 : Int) (ptr_4 : Int) (ptr_5 : Int) (ptr_6 : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (values)) = nv)) (PreH10 : (((@Zlength Int) (values_4)) = nv)) (PreH11 : (((@Zlength Int) (values_5)) = nv)) (PreH12 : (((@Zlength Int) (values_2)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (values_3)) = ((2 * nv) - 2))) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (ptr_3))
  ** ((( &( "parent" ) )) # Ptr |-> (ptr_4))
  ** ((( &( "order" ) )) # Ptr |-> (ptr_5))
  ** ((( &( "size_sub" ) )) # Ptr |-> (ptr_6))
|--
  EX head_after : Int, EX to_after : Int, EX next_after : Int, EX parent_after : Int, EX order_after : Int, EX size_after : Int,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans) ”
  &&  (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_after))
  ** ((( &( "to" ) )) # Ptr |-> (to_after))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_after))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_after))
  ** ((( &( "order" ) )) # Ptr |-> (order_after))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_after))
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (values : (List Int)) (values_2 : (List Int)) (values_3 : (List Int)) (values_4 : (List Int)) (values_5 : (List Int)) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (values)) = nv)) (PreH10 : (((@Zlength Int) (values_4)) = nv)) (PreH11 : (((@Zlength Int) (values_5)) = nv)) (PreH12 : (((@Zlength Int) (values_2)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (values_3)) = ((2 * nv) - 2))) ,
  (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
|--
  (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data)
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro nv kv edges eu_data ev_data eu ev values values_2 values_3 values_4 values_5 ans ec lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hkn:=H2.1
  have hnmax:=H2.2.1
  have hsp:
    (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
    |-- (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data) := by
    rw[H2.2.2.1]
    exact fun _ h=>h
  intro heap hh
  exact hsp heap hh

private noncomputable def canonical_solver_partial_solve_wit_29_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (ec = ((2 * nv) - 2))) (PreH3 : (1 <= lo)) (PreH4 : (lo <= (nv + 1))) (PreH5 : ((0 : Int) <= hi)) (PreH6 : (hi <= nv)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= nv)) (PreH9 : (((@Zlength Int) (head_data)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH15 : (Pre nv kv edges)) (PreH16 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH17 : (RootedOrderModel nv edges parent_data order_data)) (PreH18 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ (nv <= 100000) ” &&
  “ (kv < nv) ” &&
  “ (1 <= kv) ” &&
  “ ((Z.quot (lo + hi) 2) <= nv) ” &&
  “ (1 <= (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (head_p : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (head_data : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ec : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (ec <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (hi >= INT_MIN)) (PreH10 : (lo >= INT_MIN)) (PreH11 : (ec >= INT_MIN)) (PreH12 : (kv >= INT_MIN)) (PreH13 : (nv >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (lo <= hi)) (PreH16 : (ec = ((2 * nv) - 2))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= (nv + 1))) (PreH19 : ((0 : Int) <= hi)) (PreH20 : (hi <= nv)) (PreH21 : (1 <= ans)) (PreH22 : (ans <= nv)) (PreH23 : (((@Zlength Int) (head_data)) = nv)) (PreH24 : (((@Zlength Int) (parent_data)) = nv)) (PreH25 : (((@Zlength Int) (order_data)) = nv)) (PreH26 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH27 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((((0 : Int) <= (Znth j order_data (0 : Int))) ∧ ((Znth j order_data (0 : Int)) < nv)) ∧ ((-1) <= (Znth j parent_data (0 : Int)))) ∧ ((Znth j parent_data (0 : Int)) < nv)))) (PreH29 : (Pre nv kv edges)) (PreH30 : (AdjacencyModel nv edges head_data to_data next_data)) (PreH31 : (RootedOrderModel nv edges parent_data order_data)) (PreH32 : (SearchState nv kv edges lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (head_p))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full head_p nv head_data)
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ (1 <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= nv) ” &&
  “ (1 <= kv) ” &&
  “ (kv < nv) ” &&
  “ (nv <= 100000) ”
)

theorem proof_of_solver_partial_solve_wit_29_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_partial_solve_wit_29_pure := by
  change canonical_solver_partial_solve_wit_29_pure
  unfold canonical_solver_partial_solve_wit_29_pure
  right
  intro nv kv edges eu_data ev_data eu ev head_p to_p next_p parent_p order_p size_p head_data to_data next_data parent_data order_data ec lo hi ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  have hkn:=H29.1
  have hnmax:=H29.2.1
  have hm:=midpoint_bounds lo hi (by omega) (by omega)
  have hp0 : (1 <= (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp1 : ((Z.quot (lo + hi) 2) <= nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp2 : (1 <= kv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp3 : (kv  <  nv) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  have hp4 : (nv <= 100000) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact ⟨hp0,hp1,hp2,hp3,hp4⟩

private noncomputable def canonical_solver_partial_solve_wit_31_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (values : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ptr : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (values)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (values : (List Int)) (to_data : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ptr : Int) (to_p : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (ec >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (kv >= INT_MIN)) (PreH12 : (nv >= INT_MIN)) (PreH13 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH14 : (Pre nv kv edges)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : (1 <= lo)) (PreH17 : (lo <= (nv + 1))) (PreH18 : ((0 : Int) <= hi)) (PreH19 : (hi < lo)) (PreH20 : (hi <= nv)) (PreH21 : (((@Zlength Int) (values)) = nv)) (PreH22 : (((@Zlength Int) (parent_data)) = nv)) (PreH23 : (((@Zlength Int) (order_data)) = nv)) (PreH24 : (((@Zlength Int) (to_data)) = ((2 * nv) - 2))) (PreH25 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (to_p))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full to_p ((2 * nv) - 2) to_data)
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
)

theorem proof_of_solver_partial_solve_wit_31_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_partial_solve_wit_31_pure := by
  change canonical_solver_partial_solve_wit_31_pure
  unfold canonical_solver_partial_solve_wit_31_pure
  right
  intro nv kv edges eu_data ev_data eu ev values to_data next_data parent_data order_data ptr to_p next_p parent_p order_p size_p ans ec lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  have hkn:=H14.1
  have hnmax:=H14.2.1
  have hp0 : ((0 : Int) <= ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact hp0

private noncomputable def canonical_solver_partial_solve_wit_32_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (values : (List Int)) (values_2 : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ptr : Int) (ptr_2 : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH2 : (Pre nv kv edges)) (PreH3 : (ec = ((2 * nv) - 2))) (PreH4 : (1 <= lo)) (PreH5 : (lo <= (nv + 1))) (PreH6 : ((0 : Int) <= hi)) (PreH7 : (hi < lo)) (PreH8 : (hi <= nv)) (PreH9 : (((@Zlength Int) (values)) = nv)) (PreH10 : (((@Zlength Int) (parent_data)) = nv)) (PreH11 : (((@Zlength Int) (order_data)) = nv)) (PreH12 : (((@Zlength Int) (values_2)) = ((2 * nv) - 2))) (PreH13 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
) ∨
(
forall (nv : Int) (kv : Int) (edges : (List (Int × Int))) (eu_data : (List Int)) (ev_data : (List Int)) (eu : Int) (ev : Int) (values : (List Int)) (values_2 : (List Int)) (next_data : (List Int)) (parent_data : (List Int)) (order_data : (List Int)) (ptr : Int) (ptr_2 : Int) (next_p : Int) (parent_p : Int) (order_p : Int) (size_p : Int) (ans : Int) (ec : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (ec <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (kv <= INT_MAX)) (PreH6 : (nv <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (ec >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (kv >= INT_MIN)) (PreH12 : (nv >= INT_MIN)) (PreH13 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib.Spec  nv kv edges ans)) (PreH14 : (Pre nv kv edges)) (PreH15 : (ec = ((2 * nv) - 2))) (PreH16 : (1 <= lo)) (PreH17 : (lo <= (nv + 1))) (PreH18 : ((0 : Int) <= hi)) (PreH19 : (hi < lo)) (PreH20 : (hi <= nv)) (PreH21 : (((@Zlength Int) (values)) = nv)) (PreH22 : (((@Zlength Int) (parent_data)) = nv)) (PreH23 : (((@Zlength Int) (order_data)) = nv)) (PreH24 : (((@Zlength Int) (values_2)) = ((2 * nv) - 2))) (PreH25 : (((@Zlength Int) (next_data)) = ((2 * nv) - 2))) ,
  ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "nn" ) )) # Int |-> (nv))
  ** ((( &( "kk" ) )) # Int |-> (kv))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "ec" ) )) # Int |-> (ec))
  ** ((( &( "top" ) )) # Int |-> (nv))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.full eu (nv - 1) eu_data)
  ** (naive_C_Rules.IntArray.full ev (nv - 1) ev_data)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "k" ) )) # Int |-> (kv))
  ** ((( &( "head" ) )) # Ptr |-> (ptr))
  ** ((( &( "to" ) )) # Ptr |-> (ptr_2))
  ** ((( &( "next_edge" ) )) # Ptr |-> (next_p))
  ** ((( &( "parent" ) )) # Ptr |-> (parent_p))
  ** ((( &( "order" ) )) # Ptr |-> (order_p))
  ** ((( &( "size_sub" ) )) # Ptr |-> (size_p))
  ** (naive_C_Rules.IntArray.full next_p ((2 * nv) - 2) next_data)
  ** (naive_C_Rules.IntArray.full parent_p nv parent_data)
  ** (naive_C_Rules.IntArray.full order_p nv order_data)
  ** (naive_C_Rules.IntArray.undef_full size_p nv)
|--
  “ ((0 : Int) <= ((2 * nv) - 2)) ”
)

theorem proof_of_solver_partial_solve_wit_32_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_goal.solver_partial_solve_wit_32_pure := by
  change canonical_solver_partial_solve_wit_32_pure
  unfold canonical_solver_partial_solve_wit_32_pure
  right
  intro nv kv edges eu_data ev_data eu ev values values_2 next_data parent_data order_data ptr ptr_2 next_p parent_p order_p size_p ans ec lo hi H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  have hkn:=H14.1
  have hnmax:=H14.2.1
  have hp0 : ((0 : Int) <= ((2 * nv) - 2)) := by
    first | assumption | rfl | omega | (simp only[Zlength_replace_Znth,Zlength_cons,Zlength_nil,Zlength_app,INT_MAX,INT_MIN,Int.sub_zero] <;> first | assumption | rfl | omega)
  intro heap hh
  exact hp0

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_proof_manual
