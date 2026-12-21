import SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open FloydGraph (G)
open FloydAdjacencyMatrix2Darray SimpleC.EE.QCP_demos_LLM
open MonadLib.StateRelMonad
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false



private noncomputable def canonical_floyd_adjacency_matrix_ptr_safety_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (row_i_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj < 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (row_i_ptr))
|--
  “ ((dik + dkj) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (dik + dkj)) ”
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (row_i_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj < 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (row_i_ptr))
|--
  “ ((dik + dkj) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (dik + dkj)) ”
)

theorem proof_of_floyd_adjacency_matrix_ptr_safety_wit_6 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_safety_wit_6 := by
  change canonical_floyd_adjacency_matrix_ptr_safety_wit_6
  unfold canonical_floyd_adjacency_matrix_ptr_safety_wit_6
  left
  intro g X n dist dist_j row_k_ptr row_i_ptr k i j dkj dik dij __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  intro heap hh
  have hik:=H23 i k (by omega)
  have hkj:=H23 k j (by omega)
  have hp0 : ((dik + dkj) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((INT_MIN) <= (dik + dkj)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_safety_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 10)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < 10)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH21 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH23 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH24 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH25 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (retval))
|--
  “ ((dik + dkj) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (dik + dkj)) ”
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 10)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < 10)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH21 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH23 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH24 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH25 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "dkj" ) )) # Int |-> (dkj))
  ** ((( &( "dik" ) )) # Int |-> (dik))
  ** ((( &( "dij" ) )) # Int |-> (dij))
  ** ((( &( "row_k" ) )) # Ptr |-> (row_k_ptr))
  ** ((( &( "row_i" ) )) # Ptr |-> (retval))
|--
  “ ((dik + dkj) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (dik + dkj)) ”
)

theorem proof_of_floyd_adjacency_matrix_ptr_safety_wit_7 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_safety_wit_7 := by
  change canonical_floyd_adjacency_matrix_ptr_safety_wit_7
  unfold canonical_floyd_adjacency_matrix_ptr_safety_wit_7
  left
  intro g X n dist dist_j row_k_ptr k i j dkj dik dij retval row_ptr __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  intro heap hh
  have hik:=H25 i k (by omega)
  have hkj:=H25 k j (by omega)
  have hp0 : ((dik + dkj) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((INT_MIN) <= (dik + dkj)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (dist0 : (List (List Int))) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X)) ,
  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0)
|--
  EX dist_k : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((0 : Int))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_k) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
) ∨
(
forall (g : G) (dist0 : (List (List Int))) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X)) ,
  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0)
|--
  EX dist_k : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((0 : Int))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_k) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_1 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_1
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_1
  left
  intro g dist0 X n dist __default H1 H2
  intro heap hh
  have hm:graph_matrix_model g dist0:=hh.1
  have hrows:matrix_rows_model dist0:=hm.2
  have hn:0≤n ∧ n≤10:=H1.2
  have hshape:=hm.2.1
  have hvalues:=hm.2.2
  have hsafe:safeExec (state_model dist0) (floyd_k_from g n 0) X:=H2
  have hsp:
    (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0)
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist0)) := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist0) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist0) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist0))) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist0,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
|--
  EX dist_i : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((0 : Int))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_i) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((0 : Int))) X) ”
  &&  emp
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_2 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_2
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_2
  left
  intro g X n dist dist_k k __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro heap hh
  have hsafe:=safe_start_k dist_k g n k X H1 H8
  have hshape:=H9
  have hvalues:=H10
  have hrows:matrix_rows_model dist_k:=⟨hshape,hvalues⟩
  have hsp:
    (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_k)) := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : (k < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist_k) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist_k) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_k))) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp9 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist_k)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist_k)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_k,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
|--
  EX dist_j : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((0 : Int))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((0 : Int))) X) ”
  &&  emp
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_3 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_3
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_3
  left
  intro g X n dist dist_i k i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro heap hh
  have hsafe:=safe_start_i dist_i g n k i X H1 H10
  have hshape:=H11
  have hvalues:=H12
  have hrows:matrix_rows_model dist_i:=⟨hshape,hvalues⟩
  have hsp:
    (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_i)) := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : (k < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist_i) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist_i) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_i))) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((0 : Int))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp11 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist_i)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist_i)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_i,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH13 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist k row_ptr dist_j)
|--
  EX dist_j : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j __default))) = 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth k dist_j __default)))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist k retval dist_j)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH13 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  TT && emp 
|--
  “ (j < ((@Zlength Int) ((Znth k dist_j __default)))) ” &&
  “ (((@Zlength Int) ((Znth k dist_j __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j __default))) = 10) ”
  &&  emp
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_4 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_4
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_4
  left
  intro g X n dist dist_j k i j retval row_ptr __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hshape:matrix_shape dist_j:=by assumption
  have hrows:matrix_rows_model dist_j:=⟨hshape,by assumption⟩
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hir:=Znth_indep dist_j i __default [] (by rw[hshape.1];exact hi)
  have hkr:=Znth_indep dist_j k __default [] (by rw[hshape.1];exact hk)
  have hil:Zlength (Znth i dist_j __default)=10:=by rw[hir];exact hshape.2 i hi
  have hkl:Zlength (Znth k dist_j __default)=10:=by rw[hkr];exact hshape.2 k hk
  have hsp:
    (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist k row_ptr dist_j)
    |-- (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist k retval (dist_j)) := by
    rw[H1]
    cancel
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : (k < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : (k < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp9 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : (i < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp11 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp12 : (j < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp13 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp14 : (j < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp15 : (((@Zlength Int) ((Znth i (dist_j) __default))) = 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp16 : (((@Zlength Int) ((Znth k (dist_j) __default))) = 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp17 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp18 : (j < ((@Zlength Int) ((Znth k (dist_j) __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp19 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist_j) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist_j) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp20 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_j))) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp21 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp22 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_j,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < ((@Zlength Int) ((Znth k dist_j __default))))) (PreH21 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH23 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray.full row_k_ptr ((@Zlength Int) ((Znth k dist_j __default))) (Znth k dist_j __default))
  ** (naive_C_Rules.IntPtrArray2.missing_i dist 10 k row_k_ptr dist_j)
  ** (((dist + (k * sizeof(PTR)))) # Ptr |-> (row_k_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (row_k_ptr : Int) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < ((@Zlength Int) ((Znth k dist_j __default))))) (PreH21 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH22 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH23 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray.full row_k_ptr ((@Zlength Int) ((Znth k dist_j __default))) (Znth k dist_j __default))
  ** (naive_C_Rules.IntPtrArray2.missing_i dist 10 k row_k_ptr dist_j)
  ** (((dist + (k * sizeof(PTR)))) # Ptr |-> (row_k_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_5 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_5
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_5
  left
  intro g X n dist dist_j row_k_ptr k i j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  have hmerge := naive_C_Rules.IntPtrArray2.missing_i_merge_to_full
    dist k 10 row_k_ptr dist_j (Znth k dist_j __default) (by omega)
  rw [replace_Znth_Znth] at hmerge
  sep_apply hmerge
  intro heap hh
  have hshape:matrix_shape dist_j:=by assumption
  have hrows:matrix_rows_model dist_j:=by assumption
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hir:=Znth_indep dist_j i __default [] (by rw[hshape.1];exact hi)
  have hkr:=Znth_indep dist_j k __default [] (by rw[hshape.1];exact hk)
  have hil:Zlength (Znth i dist_j __default)=10:=by rw[hir];exact hshape.2 i hi
  have hkl:Zlength (Znth k dist_j __default)=10:=by rw[hkr];exact hshape.2 k hk
  have hsp:
    (naive_C_Rules.IntPtrArray2.full dist 10 dist_j)
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_j)) := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : (k < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : (k < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp9 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : (i < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp11 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp12 : (j < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp13 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp14 : (j < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp15 : (((@Zlength Int) ((Znth i (dist_j) __default))) = 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp16 : (((@Zlength Int) ((Znth k (dist_j) __default))) = 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp17 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp18 : (k < ((@Zlength Int) ((Znth i (dist_j) __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp19 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp20 : (j < ((@Zlength Int) ((Znth i (dist_j) __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp21 : (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) = (Znth j (Znth k (dist_j) __default) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp22 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist_j) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist_j) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp23 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_j))) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp24 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_j,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (retval = row_ptr)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : ((0 : Int) <= k)) (PreH21 : (k < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH24 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH25 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH26 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (k * sizeof(INT)))) # Int |-> (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (naive_C_Rules.IntArray.missing_i row_ptr k (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ (dkj = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) = (Znth k (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH4 : (retval = row_ptr)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 10)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < 10)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH21 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH22 : ((0 : Int) <= k)) (PreH23 : (k < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH26 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH27 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH28 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH30 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (k * sizeof(INT)))) # Int |-> (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (naive_C_Rules.IntArray.missing_i row_ptr k (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < ((@Zlength Int) ((Znth i dist_j_2 __default)))) ” &&
  “ (dkj = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) = (Znth k (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_6 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_6
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_6
  left
  intro g X n dist dist_j k i j dkj retval row_ptr __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hshape:matrix_shape dist_j:=by assumption
  have hrows:matrix_rows_model dist_j:=by assumption
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hir:=Znth_indep dist_j i __default [] (by rw[hshape.1];exact hi)
  have hkr:=Znth_indep dist_j k __default [] (by rw[hshape.1];exact hk)
  have hil:Zlength (Znth i dist_j __default)=10:=by rw[hir];exact hshape.2 i hi
  have hkl:Zlength (Znth k dist_j __default)=10:=by rw[hkr];exact hshape.2 k hk
  have hsp:
    (((retval + (k * sizeof(INT)))) # Int |-> (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (naive_C_Rules.IntArray.missing_i row_ptr k (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_j)) := by
    unfold GraphMatrixPtr.store_graph
    apply _derivable1_andp_intros
    · intro h hh;exact hrows
    · rw[H2,hir]
      have hcell: ((row_ptr+k*sizeof(INT)) # Int |-> (Znth k (Znth i dist_j []) 0)) ** naive_C_Rules.IntArray.missing_i row_ptr k 0 (Zlength (Znth i dist_j [])) (Znth i dist_j []) |-- naive_C_Rules.IntArray.full row_ptr (Zlength (Znth i dist_j [])) (replace_Znth k (Znth k (Znth i dist_j []) 0) (Znth i dist_j [])):=naive_C_Rules.IntArray.missing_i_merge_to_full row_ptr k (Zlength (Znth i dist_j [])) (Znth k (Znth i dist_j []) 0) (Znth i dist_j []) (by rw[hshape.2 i hi];unfold storage_index FloydGraph.max_vertices at *;omega)
      sep_apply hcell
      rw[replace_Znth_Znth]
      have hmerge: ((dist+i*sizeof(PTR)) # Ptr |-> row_ptr) ** naive_C_Rules.IntArray.full row_ptr (Zlength (Znth i dist_j [])) (Znth i dist_j []) ** naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j |-- naive_C_Rules.IntPtrArray2.full dist 10 (replace_Znth i (Znth i dist_j []) dist_j):=naive_C_Rules.IntPtrArray2.missing_i_merge_to_full dist i 10 row_ptr dist_j (Znth i dist_j []) (by exact hi)
      sep_apply hmerge
      rw[replace_Znth_Znth]
      cancel
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : (k < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : (k < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp9 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : (i < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp11 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp12 : (j < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp13 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp14 : (j < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp15 : (((@Zlength Int) ((Znth i (dist_j) __default))) = 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp16 : (((@Zlength Int) ((Znth k (dist_j) __default))) = 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp17 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp18 : (j < ((@Zlength Int) ((Znth i (dist_j) __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp19 : (dkj = (Znth j (Znth k (dist_j) __default) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp20 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) = (Znth k (Znth i (dist_j) __default) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp21 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist_j) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist_j) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp22 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_j))) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp23 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp24 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_j,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (retval = row_ptr)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : ((0 : Int) <= j)) (PreH21 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH22 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH23 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH24 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (naive_C_Rules.IntArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ (dkj = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ (dik = (Znth k (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))) = (Znth j (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH4 : (retval = row_ptr)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 10)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < 10)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH21 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j < ((@Zlength Int) ((Znth i dist_j __default))))) (PreH24 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH25 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH26 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH27 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (naive_C_Rules.IntArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < 10) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < 10) ” &&
  “ (((@Zlength Int) ((Znth i dist_j_2 __default))) = 10) ” &&
  “ (((@Zlength Int) ((Znth k dist_j_2 __default))) = 10) ” &&
  “ (dkj = (Znth j (Znth k dist_j_2 __default) (0 : Int))) ” &&
  “ (dik = (Znth k (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))) = (Znth j (Znth i dist_j_2 __default) (0 : Int))) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_7 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_7
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_7
  left
  intro g X n dist dist_j k i j dkj dik retval row_ptr __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hshape:matrix_shape dist_j:=by assumption
  have hrows:matrix_rows_model dist_j:=by assumption
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hir:=Znth_indep dist_j i __default [] (by rw[hshape.1];exact hi)
  have hkr:=Znth_indep dist_j k __default [] (by rw[hshape.1];exact hk)
  have hil:Zlength (Znth i dist_j __default)=10:=by rw[hir];exact hshape.2 i hi
  have hkl:Zlength (Znth k dist_j __default)=10:=by rw[hkr];exact hshape.2 k hk
  have hsp:
    (((retval + (j * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (naive_C_Rules.IntArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_j)) := by
    unfold GraphMatrixPtr.store_graph
    apply _derivable1_andp_intros
    · intro h hh;exact hrows
    · rw[H2,hir]
      have hcell: ((row_ptr+j*sizeof(INT)) # Int |-> (Znth j (Znth i dist_j []) 0)) ** naive_C_Rules.IntArray.missing_i row_ptr j 0 (Zlength (Znth i dist_j [])) (Znth i dist_j []) |-- naive_C_Rules.IntArray.full row_ptr (Zlength (Znth i dist_j [])) (replace_Znth j (Znth j (Znth i dist_j []) 0) (Znth i dist_j [])):=naive_C_Rules.IntArray.missing_i_merge_to_full row_ptr j (Zlength (Znth i dist_j [])) (Znth j (Znth i dist_j []) 0) (Znth i dist_j []) (by rw[hshape.2 i hi];unfold storage_index FloydGraph.max_vertices at *;omega)
      sep_apply hcell
      rw[replace_Znth_Znth]
      have hmerge: ((dist+i*sizeof(PTR)) # Ptr |-> row_ptr) ** naive_C_Rules.IntArray.full row_ptr (Zlength (Znth i dist_j [])) (Znth i dist_j []) ** naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j |-- naive_C_Rules.IntPtrArray2.full dist 10 (replace_Znth i (Znth i dist_j []) dist_j):=naive_C_Rules.IntPtrArray2.missing_i_merge_to_full dist i 10 row_ptr dist_j (Znth i dist_j []) (by exact hi)
      sep_apply hmerge
      rw[replace_Znth_Znth]
      cancel
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : (k < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : (k < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp9 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : (i < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp11 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp12 : (j < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp13 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp14 : (j < 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp15 : (((@Zlength Int) ((Znth i (dist_j) __default))) = 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp16 : (((@Zlength Int) ((Znth k (dist_j) __default))) = 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp17 : (dkj = (Znth j (Znth k (dist_j) __default) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp18 : (dik = (Znth k (Znth i (dist_j) __default) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp19 : (((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))) = (Znth j (Znth i (dist_j) __default) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp20 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist_j) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist_j) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp21 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_j))) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp22 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp23 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_j,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_8_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH2 : (retval = row_ptr)) (PreH3 : ((dik + dkj) < dij)) (PreH4 : (dkj < 1000000000)) (PreH5 : (dik < 1000000000)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 10)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < n)) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < 10)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < 10)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < 10)) (PreH21 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH22 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH23 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH24 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH25 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH26 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH27 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (j * sizeof(INT)))) # Int |-> ((dik + dkj)))
  ** (naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (naive_C_Rules.IntArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) (retval : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((dik + dkj) <= INT_MAX)) (PreH2 : ((dik + dkj) >= INT_MIN)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH4 : (retval = row_ptr)) (PreH5 : ((dik + dkj) < dij)) (PreH6 : (dkj < 1000000000)) (PreH7 : (dik < 1000000000)) (PreH8 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 10)) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < n)) (PreH13 : ((0 : Int) <= k)) (PreH14 : (k < 10)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < 10)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j < 10)) (PreH23 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH24 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH25 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH26 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH27 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH28 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH29 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH30 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH31 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (((retval + (j * sizeof(INT)))) # Int |-> ((dik + dkj)))
  ** (naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (naive_C_Rules.IntArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX dist_j : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_1 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_8_1 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_8_1
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_8_1
  left
  intro g X n dist dist_j k i j dkj dik dij retval row_ptr __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hshape:matrix_shape dist_j:=by assumption
  have hvalues:matrix_values_safe dist_j:=by assumption
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hj:storage_index j:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hik:=cell_default dist_j __default i k hshape hi hk
  have hkj:=cell_default dist_j __default k j hshape hk hj
  have hij:=cell_default dist_j __default i j hshape hi hj
  have hstep:=safe_step dist_j g n k i j X (by omega) (by assumption)
  have hbetter:physical_cell dist_j i k+physical_cell dist_j k j<physical_cell dist_j i j:=by omega
  have hval:0≤physical_cell dist_j i k+physical_cell dist_j k j ∧ physical_cell dist_j i k+physical_cell dist_j k j≤FloydGraph.infinity:=by have ha:=hvalues i k hi hk;have hb:=hvalues k j hk hj;have hc:=hvalues i j hi hj;omega
  have hsafe:=safe_update_next dist_j _ i j k _ X (fun s hs=>state_model_update dist_j s i j k hshape hs hi hj hk hbetter) hstep
  have hnewshape:=update_shape dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j) hshape hi
  have hnewvalues:=update_values dist_j i j _ hshape hvalues hi hj hval
  have hrows:matrix_rows_model (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j)):=⟨hnewshape,hnewvalues⟩
  have hsp:
    (((retval + (j * sizeof(INT)))) # Int |-> ((dik + dkj)))
  ** (naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j)
  ** (naive_C_Rules.IntArray.missing_i row_ptr j (0 : Int) ((@Zlength Int) ((Znth i dist_j __default))) (Znth i dist_j __default))
  ** (((dist + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j))) := by
    unfold GraphMatrixPtr.store_graph
    apply _derivable1_andp_intros
    · intro h hh;exact hrows
    · rw[H2]
      have hv: dik+dkj=physical_cell dist_j i k+physical_cell dist_j k j:=by omega
      rw[hv,Znth_indep dist_j i __default [] (by rw[hshape.1];exact hi)]
      have hcell: ((row_ptr+j*sizeof(INT)) # Int |-> (physical_cell dist_j i k+physical_cell dist_j k j)) ** naive_C_Rules.IntArray.missing_i row_ptr j 0 (Zlength (Znth i dist_j [])) (Znth i dist_j []) |-- naive_C_Rules.IntArray.full row_ptr (Zlength (Znth i dist_j [])) (replace_Znth j (physical_cell dist_j i k+physical_cell dist_j k j) (Znth i dist_j [])):=naive_C_Rules.IntArray.missing_i_merge_to_full row_ptr j (Zlength (Znth i dist_j [])) (physical_cell dist_j i k+physical_cell dist_j k j) (Znth i dist_j []) (by rw[hshape.2 i hi];exact hj)
      sep_apply hcell
      have hmerge: ((dist+i*sizeof(PTR)) # Ptr |-> row_ptr) ** naive_C_Rules.IntArray.full row_ptr (Zlength (replace_Znth j (physical_cell dist_j i k+physical_cell dist_j k j) (Znth i dist_j []))) (replace_Znth j (physical_cell dist_j i k+physical_cell dist_j k j) (Znth i dist_j [])) ** naive_C_Rules.IntPtrArray2.missing_i dist 10 i row_ptr dist_j |-- naive_C_Rules.IntPtrArray2.full dist 10 (replace_Znth i (replace_Znth j (physical_cell dist_j i k+physical_cell dist_j k j) (Znth i dist_j [])) dist_j):=naive_C_Rules.IntPtrArray2.missing_i_merge_to_full dist i 10 row_ptr dist_j (replace_Znth j (physical_cell dist_j i k+physical_cell dist_j k j) (Znth i dist_j [])) (by exact hi)
      simp only[Zlength_replace_Znth] at hmerge
      sep_apply hmerge
      unfold updated_matrix
      cancel
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : (k < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j)) __default) (0 : Int))) ∧ ((Znth c (Znth r (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j)) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j)))) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp11 : (FloydAdjacencyMatrix2Darray.matrix_shape (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_8_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 10)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k < n)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < 10)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < 10)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < n)) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH19 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH21 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH22 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH23 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH24 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ”
  &&  emp
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_2 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_8_2 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_8_2
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_8_2
  left
  intro g X n dist dist_j k i j dkj dik dij __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  intro heap hh
  have hshape:matrix_shape dist_j:=by assumption
  have hvalues:matrix_values_safe dist_j:=by assumption
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hj:storage_index j:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hik:=cell_default dist_j __default i k hshape hi hk
  have hkj:=cell_default dist_j __default k j hshape hk hj
  have hij:=cell_default dist_j __default i j hshape hi hj
  have hstep:=safe_step dist_j g n k i j X (by omega) (by assumption)
  have hsafe:=safe_update_next dist_j dist_j i j k _ X (fun s hs=>state_model_no_update dist_j s i j k hs hi hj hk (Or.inl (by unfold FloydGraph.infinity;omega))) hstep
  have hrows:matrix_rows_model dist_j:=⟨hshape,hvalues⟩
  have hsp:
    (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_j)) := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : (k < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist_j) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist_j) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_j))) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp11 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_j,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_8_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH20 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH21 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH22 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < 10)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < 10)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH18 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH20 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH21 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH22 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH23 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ”
  &&  emp
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_3 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_8_3 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_8_3
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_8_3
  left
  intro g X n dist dist_j k i j dkj dik dij __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hshape:matrix_shape dist_j:=by assumption
  have hvalues:matrix_values_safe dist_j:=by assumption
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hj:storage_index j:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hik:=cell_default dist_j __default i k hshape hi hk
  have hkj:=cell_default dist_j __default k j hshape hk hj
  have hij:=cell_default dist_j __default i j hshape hi hj
  have hstep:=safe_step dist_j g n k i j X (by omega) (by assumption)
  have hsafe:=safe_update_next dist_j dist_j i j k _ X (fun s hs=>state_model_no_update dist_j s i j k hs hi hj hk (Or.inr (Or.inl (by unfold FloydGraph.infinity;omega)))) hstep
  have hrows:matrix_rows_model dist_j:=⟨hshape,hvalues⟩
  have hsp:
    (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_j)) := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : (k < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist_j) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist_j) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_j))) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp11 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_j,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_8_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((dik + dkj) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 10)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < 10)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < 10)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH20 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH22 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH23 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH24 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  EX dist_j_2 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j_2 __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j_2 __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) (dkj : Int) (dik : Int) (dij : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((dik + dkj) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 10)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < n)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < 10)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < 10)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < n)) (PreH17 : ((0 : Int) <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Int) ((Znth i dist_j __default))) = 10)) (PreH20 : (((@Zlength Int) ((Znth k dist_j __default))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j __default) (0 : Int)))) (PreH22 : (dik = (Znth k (Znth i dist_j __default) (0 : Int)))) (PreH23 : (dij = (Znth j (Znth i dist_j __default) (0 : Int)))) (PreH24 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH25 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) ”
  &&  emp
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_4 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_8_4 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_8_4
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_8_4
  left
  intro g X n dist dist_j k i j dkj dik dij __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
  intro heap hh
  have hshape:matrix_shape dist_j:=by assumption
  have hvalues:matrix_values_safe dist_j:=by assumption
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hj:storage_index j:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hik:=cell_default dist_j __default i k hshape hi hk
  have hkj:=cell_default dist_j __default k j hshape hk hj
  have hij:=cell_default dist_j __default i j hshape hi hj
  have hstep:=safe_step dist_j g n k i j X (by omega) (by assumption)
  have hsafe:=safe_update_next dist_j dist_j i j k _ X (fun s hs=>state_model_no_update dist_j s i j k hs hi hj hk (Or.inr (Or.inr (by omega)))) hstep
  have hrows:matrix_rows_model dist_j:=⟨hshape,hvalues⟩
  have hsp:
    (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_j)) := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : (k < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist_j) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist_j) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_j))) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp11 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_j,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH12 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
|--
  EX dist_i : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((i + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_i) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
  ** ((( &( "j" ) )) # Int |->_)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH12 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((i + 1))) X) ”
  &&  emp
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_9 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_9 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_9
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_9
  left
  intro g X n dist dist_j k i j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hsafe:=safe_done_j dist_j g n k i j X H1 (by assumption)
  have hshape:matrix_shape dist_j:=by assumption
  have hvalues:matrix_values_safe dist_j:=by assumption
  have hrows:matrix_rows_model dist_j:=⟨hshape,hvalues⟩
  have hsp:
    ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_j))
  ** ((( &( "j" ) )) # Int |->_) := by
    sep_apply (naive_C_Rules.store_int_undef_store_int (&("j")) j)
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : (k < n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist_j) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist_j) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_j))) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((i + 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp9 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist_j)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_j,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
|--
  EX dist_k : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 10) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000))) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((k + 1))) X) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_k) ” &&
  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
  ** ((( &( "i" ) )) # Int |->_)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((k + 1))) X) ”
  &&  emp
)

theorem proof_of_floyd_adjacency_matrix_ptr_entail_wit_10 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_entail_wit_10 := by
  change canonical_floyd_adjacency_matrix_ptr_entail_wit_10
  unfold canonical_floyd_adjacency_matrix_ptr_entail_wit_10
  left
  intro g X n dist dist_i k i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hsafe:=safe_done_i dist_i g n k i X H1 (by assumption)
  have hshape:matrix_shape dist_i:=by assumption
  have hvalues:matrix_values_safe dist_i:=by assumption
  have hrows:matrix_rows_model dist_i:=⟨hshape,hvalues⟩
  have hsp:
    ((( &( "i" ) )) # Int |-> (i))
  ** (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_i))
  ** ((( &( "i" ) )) # Int |->_) := by
    sep_apply (naive_C_Rules.store_int_undef_store_int (&("i")) i)
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hp0 : (FloydAdjacencyMatrix2Darray.graph_has_size g n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp2 : (n <= 10) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp3 : ((0 : Int) <= (k + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp4 : ((k + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp5 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (dist_i) __default) (0 : Int))) ∧ ((Znth c (Znth r (dist_i) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp6 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_i))) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((k + 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp7 : (FloydAdjacencyMatrix2Darray.matrix_shape (dist_i)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp8 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (dist_i)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_i,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
|--
  EX dist1 : (List (List Int)),
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist1)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  TT && emp 
|--
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  emp
)

theorem proof_of_floyd_adjacency_matrix_ptr_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_return_wit_1 := by
  change canonical_floyd_adjacency_matrix_ptr_return_wit_1
  unfold canonical_floyd_adjacency_matrix_ptr_return_wit_1
  left
  intro g X n dist dist_k k __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro heap hh
  have hsafe:=safe_done_k dist_k g n k X H1 H8
  have hshape:=H9
  have hvalues:=H10
  have hrows:matrix_rows_model dist_k:=⟨hshape,hvalues⟩
  have hsp:
    (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
    |-- (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_k)) := by
    unfold GraphMatrixPtr.store_graph
    entailer!
  have hp0 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_k))) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_k,hp0,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (g : G) (dist0 : (List (List Int))) (n : Int) (dist : Int) ,
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ (FloydAdjacencyMatrix2Darray.floyd_init_matrix g dist0) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0))
|--
  EX g_2 : G,
  EX dist0_2 : (List (List Int)),
  EX X : (Unit -> (state -> Prop)),
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g_2 n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist0_2)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g_2) (n)) X) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g_2)) dist dist0_2))
  **
  (  (EX dist1_2 : (List (List Int)),
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist1_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1_2))
  -*
  (EX dist1 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.floyd_shortest_matrix g dist1) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1)))

theorem proof_of_floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_goal.floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec := by
  change canonical_floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec
  unfold canonical_floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec
  intro g dist0 n dist
  unfold GraphMatrixPtr.store_graph
  pureIntros
  have hn:graph_has_size g n:=by assumption
  have hi:floyd_init_matrix g dist0:=by assumption
  have hm:graph_matrix_model g dist0:=by assumption
  have hsafe:safeExec (state_model dist0) (floyd_indexed_program g n) (fun _=>floyd_shortest_state g):=by
    refine ⟨state_of_matrix dist0,state_of_matrix_model__spec_result dist0 hm.2.2,?_⟩
    intro a t ht
    exact floyd_indexed_program_Hoare_correct g n hm.1.1 (floyd_nonnegative_edges_no_negative_cycle g (matrix_model_nonnegative_edges g dist0 hm.1 hm.2.2)) hn _ a t hi ht
  Exists g dist0 (fun (_:Unit)=>floyd_shortest_state g)
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros rows
  pureIntros
  have hr:safeExec (state_model rows) (ret ()) (fun _=>floyd_shortest_state g):=by assumption
  have hrows:matrix_rows_model rows:=by assumption
  obtain ⟨s,hs,hpost⟩:=hr
  have hshort:floyd_shortest_matrix g rows:=⟨hrows.1,hrows.2,s,hs,hpost () s ⟨rfl,rfl⟩⟩
  Exists rows
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_ptr_proof_manual
