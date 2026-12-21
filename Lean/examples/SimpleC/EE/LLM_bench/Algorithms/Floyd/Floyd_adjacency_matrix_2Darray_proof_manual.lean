import SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_proof_manual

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



private noncomputable def canonical_floyd_adjacency_matrix_2Darray_safety_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) < 1000000000)) (PreH2 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))))) ”
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) < 1000000000)) (PreH2 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))))) ”
)

theorem proof_of_floyd_adjacency_matrix_2Darray_safety_wit_6 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_safety_wit_6 := by
  change canonical_floyd_adjacency_matrix_2Darray_safety_wit_6
  unfold canonical_floyd_adjacency_matrix_2Darray_safety_wit_6
  left
  intro g X n dist dist_j k i j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hik:=H14 i k (by omega)
  have hkj:=H14 k j (by omega)
  have hp0 : ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((INT_MIN) <= (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_safety_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) < ((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) < 1000000000)) (PreH3 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 10)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))))) ”
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) < ((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) < 1000000000)) (PreH3 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 10)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))))) ”
)

theorem proof_of_floyd_adjacency_matrix_2Darray_safety_wit_7 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_safety_wit_7 := by
  change canonical_floyd_adjacency_matrix_2Darray_safety_wit_7
  unfold canonical_floyd_adjacency_matrix_2Darray_safety_wit_7
  left
  intro g X n dist dist_j k i j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro heap hh
  have hik:=H15 i k (by omega)
  have hkj:=H15 k j (by omega)
  have hp0 : ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp1 : ((INT_MIN) <= (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (dist0 : (List (List Int))) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X)) ,
  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
) ∨
(
forall (g : G) (dist0 : (List (List Int))) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH2 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X)) ,
  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
)

theorem proof_of_floyd_adjacency_matrix_2Darray_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_entail_wit_1 := by
  change canonical_floyd_adjacency_matrix_2Darray_entail_wit_1
  unfold canonical_floyd_adjacency_matrix_2Darray_entail_wit_1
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
    (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0)
    |-- (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist0)) := by
    unfold GraphMatrixFlat.store_graph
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

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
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

theorem proof_of_floyd_adjacency_matrix_2Darray_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_entail_wit_2 := by
  change canonical_floyd_adjacency_matrix_2Darray_entail_wit_2
  unfold canonical_floyd_adjacency_matrix_2Darray_entail_wit_2
  left
  intro g X n dist dist_k k __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro heap hh
  have hsafe:=safe_start_k dist_k g n k X H1 H8
  have hshape:=H9
  have hvalues:=H10
  have hrows:matrix_rows_model dist_k:=⟨hshape,hvalues⟩
  have hsp:
    (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
    |-- (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_k)) := by
    unfold GraphMatrixFlat.store_graph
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

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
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

theorem proof_of_floyd_adjacency_matrix_2Darray_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_entail_wit_3 := by
  change canonical_floyd_adjacency_matrix_2Darray_entail_wit_3
  unfold canonical_floyd_adjacency_matrix_2Darray_entail_wit_3
  left
  intro g X n dist dist_i k i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro heap hh
  have hsafe:=safe_start_i dist_i g n k i X H1 H10
  have hshape:=H11
  have hvalues:=H12
  have hrows:matrix_rows_model dist_i:=⟨hshape,hvalues⟩
  have hsp:
    (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
    |-- (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_i)) := by
    unfold GraphMatrixFlat.store_graph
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

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) < ((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) < 1000000000)) (PreH3 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 10)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 ((@replace_Znth (List Int)) (i) (((@replace_Znth Int) (j) ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))))) ((Znth i dist_j __default)))) (dist_j)))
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) < ((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) < 1000000000)) (PreH3 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 10)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 ((@replace_Znth (List Int)) (i) (((@replace_Znth Int) (j) ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))))) ((Znth i dist_j __default)))) (dist_j)))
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
)

theorem proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_1 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_entail_wit_4_1 := by
  change canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_1
  unfold canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_1
  left
  intro g X n dist dist_j k i j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro heap hh
  have hshape:=H17
  have hvalues:=H18
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hj:storage_index j:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hik:=cell_default dist_j __default i k hshape hi hk
  have hkj:=cell_default dist_j __default k j hshape hk hj
  have hij:=cell_default dist_j __default i j hshape hi hj
  have hstep:=safe_step dist_j g n k i j X H5 H16
  have hbetter:physical_cell dist_j i k+physical_cell dist_j k j<physical_cell dist_j i j:=by rw[←hik,←hkj,←hij];exact H1
  have hval:0≤physical_cell dist_j i k+physical_cell dist_j k j ∧ physical_cell dist_j i k+physical_cell dist_j k j≤FloydGraph.infinity:=by have ha:=hvalues i k hi hk;have hb:=hvalues k j hk hj;have hc:=hvalues i j hi hj;omega
  have hsafe:=safe_update_next dist_j _ i j k _ X (fun s hs=>state_model_update dist_j s i j k hshape hs hi hj hk hbetter) hstep
  have hnewshape:=update_shape dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j) hshape hi
  have hnewvalues:=update_values dist_j i j _ hshape hvalues hi hj hval
  have hrows:matrix_rows_model (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j)):=⟨hnewshape,hnewvalues⟩
  have hsp:
    (naive_C_Rules.IntArray2.full dist 10 10 ((@replace_Znth (List Int)) (i) (((@replace_Znth Int) (j) ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))))) ((Znth i dist_j __default)))) (dist_j)))
    |-- (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j))) := by
    unfold GraphMatrixFlat.store_graph
    rw[hik,hkj,Znth_indep dist_j i __default [] (by rw[hshape.1];exact hi)]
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
  have hp9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j)) __default) (0 : Int))) ∧ ((Znth c (Znth r (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j)) __default) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j)))) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1))) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp11 : (FloydAdjacencyMatrix2Darray.matrix_shape (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  have hp12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe (updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨updated_matrix dist_j i j (physical_cell dist_j i k+physical_cell dist_j k j),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) >= 1000000000)) (PreH2 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) >= 1000000000)) (PreH2 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 10)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k < n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH15 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
)

theorem proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_2 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_entail_wit_4_2 := by
  change canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_2
  unfold canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_2
  left
  intro g X n dist dist_j k i j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hshape:=H16
  have hvalues:=H17
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hj:storage_index j:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hik:=cell_default dist_j __default i k hshape hi hk
  have hkj:=cell_default dist_j __default k j hshape hk hj
  have hij:=cell_default dist_j __default i j hshape hi hj
  have hstep:=safe_step dist_j g n k i j X H4 H15
  have hsafe:=safe_update_next dist_j dist_j i j k _ X (fun s hs=>state_model_no_update dist_j s i j k hs hi hj hk (Or.inl (by rw[←hkj];exact H1))) hstep
  have hrows:matrix_rows_model dist_j:=⟨hshape,hvalues⟩
  have hsp:
    (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
    |-- (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_j)) := by
    unfold GraphMatrixFlat.store_graph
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

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH3 : (j < n)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 10)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= n)) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH3 : (j < n)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 10)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k < n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= j)) (PreH12 : (j <= n)) (PreH13 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH14 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
)

theorem proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_3 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_entail_wit_4_3 := by
  change canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_3
  unfold canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_3
  left
  intro g X n dist dist_j k i j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  intro heap hh
  have hshape:=H15
  have hvalues:=H16
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hj:storage_index j:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hik:=cell_default dist_j __default i k hshape hi hk
  have hkj:=cell_default dist_j __default k j hshape hk hj
  have hij:=cell_default dist_j __default i j hshape hi hj
  have hstep:=safe_step dist_j g n k i j X H3 H14
  have hsafe:=safe_update_next dist_j dist_j i j k _ X (fun s hs=>state_model_no_update dist_j s i j k hs hi hj hk (Or.inr (Or.inl (by rw[←hik];exact H1)))) hstep
  have hrows:matrix_rows_model dist_j:=⟨hshape,hvalues⟩
  have hsp:
    (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
    |-- (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_j)) := by
    unfold GraphMatrixFlat.store_graph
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

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) >= ((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) < 1000000000)) (PreH3 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 10)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
) ∨
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) + ((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int)))) >= ((@Znth Int) (j) ((Znth i dist_j __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth k dist_j __default)) ((0 : Int))) < 1000000000)) (PreH3 : (((@Znth Int) (k) ((Znth i dist_j __default)) ((0 : Int))) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j)) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 10)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k < n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH16 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2)
)

theorem proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_4 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_entail_wit_4_4 := by
  change canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_4
  unfold canonical_floyd_adjacency_matrix_2Darray_entail_wit_4_4
  left
  intro g X n dist dist_j k i j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro heap hh
  have hshape:=H17
  have hvalues:=H18
  have hi:storage_index i:=by unfold storage_index FloydGraph.max_vertices;omega
  have hj:storage_index j:=by unfold storage_index FloydGraph.max_vertices;omega
  have hk:storage_index k:=by unfold storage_index FloydGraph.max_vertices;omega
  have hik:=cell_default dist_j __default i k hshape hi hk
  have hkj:=cell_default dist_j __default k j hshape hk hj
  have hij:=cell_default dist_j __default i j hshape hi hj
  have hstep:=safe_step dist_j g n k i j X H5 H16
  have hsafe:=safe_update_next dist_j dist_j i j k _ X (fun s hs=>state_model_no_update dist_j s i j k hs hi hj hk (Or.inr (Or.inr (by rw[←hik,←hkj,←hij];exact H1)))) hstep
  have hrows:matrix_rows_model dist_j:=⟨hshape,hvalues⟩
  have hsp:
    (naive_C_Rules.IntArray2.full dist 10 10 dist_j)
    |-- (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_j)) := by
    unfold GraphMatrixFlat.store_graph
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

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_j : (List (List Int))) (k : Int) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_j __default) (0 : Int))) ∧ ((Znth c (Znth r dist_j __default) (0 : Int)) <= 1000000000)))) (PreH12 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X)) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j)) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j)) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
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

theorem proof_of_floyd_adjacency_matrix_2Darray_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_entail_wit_5 := by
  change canonical_floyd_adjacency_matrix_2Darray_entail_wit_5
  unfold canonical_floyd_adjacency_matrix_2Darray_entail_wit_5
  left
  intro g X n dist dist_j k i j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hsafe:=safe_done_j dist_j g n k i j X H1 H12
  have hshape:=H13
  have hvalues:=H14
  have hrows:matrix_rows_model dist_j:=⟨hshape,hvalues⟩
  have hsp:
    ((( &( "j" ) )) # Int |-> (j))
  ** (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j)
    |-- (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_j))
  ** ((( &( "j" ) )) # Int |->_) := by
    sep_apply (naive_C_Rules.store_int_undef_store_int (&("j")) j)
    unfold GraphMatrixFlat.store_graph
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

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_i : (List (List Int))) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k < n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_i __default) (0 : Int))) ∧ ((Znth c (Znth r dist_i __default) (0 : Int)) <= 1000000000)))) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X)) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i)) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i)) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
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
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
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

theorem proof_of_floyd_adjacency_matrix_2Darray_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_entail_wit_6 := by
  change canonical_floyd_adjacency_matrix_2Darray_entail_wit_6
  unfold canonical_floyd_adjacency_matrix_2Darray_entail_wit_6
  left
  intro g X n dist dist_i k i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hsafe:=safe_done_i dist_i g n k i X H1 H10
  have hshape:=H11
  have hvalues:=H12
  have hrows:matrix_rows_model dist_i:=⟨hshape,hvalues⟩
  have hsp:
    ((( &( "i" ) )) # Int |-> (i))
  ** (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i)
    |-- (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_i))
  ** ((( &( "i" ) )) # Int |->_) := by
    sep_apply (naive_C_Rules.store_int_undef_store_int (&("i")) i)
    unfold GraphMatrixFlat.store_graph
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

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (g : G) (X : (Unit -> (state -> Prop))) (n : Int) (dist : Int) (dist_k : (List (List Int))) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 10)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Int), forall (c : Int), ((((((0 : Int) <= r) ∧ (r < 10)) ∧ ((0 : Int) <= c)) ∧ (c < 10)) -> (((0 : Int) <= (Znth c (Znth r dist_k __default) (0 : Int))) ∧ ((Znth c (Znth r dist_k __default) (0 : Int)) <= 1000000000)))) (PreH8 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X)) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k)) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k)) ,
  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
|--
  EX dist1 : (List (List Int)),
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist1)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1)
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

theorem proof_of_floyd_adjacency_matrix_2Darray_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_return_wit_1 := by
  change canonical_floyd_adjacency_matrix_2Darray_return_wit_1
  unfold canonical_floyd_adjacency_matrix_2Darray_return_wit_1
  left
  intro g X n dist dist_k k __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro heap hh
  have hsafe:=safe_done_k dist_k g n k X H1 H8
  have hshape:=H9
  have hvalues:=H10
  have hrows:matrix_rows_model dist_k:=⟨hshape,hvalues⟩
  have hsp:
    (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k)
    |-- (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist (dist_k)) := by
    unfold GraphMatrixFlat.store_graph
    entailer!
  have hp0 : ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model ((dist_k))) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | intro r c hc;apply matrix_values_safe_Znth_default <;> first | assumption | (change (0≤r ∧ r<10) ∧ 0≤c ∧ c<10;omega))
  exact ⟨dist_k,hp0,hsp heap hh⟩

private noncomputable def canonical_floyd_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (g : G) (dist0 : (List (List Int))) (n : Int) (dist : Int) ,
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n) ” &&
  “ (FloydAdjacencyMatrix2Darray.floyd_init_matrix g dist0) ”
  &&  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0))
|--
  EX g_2 : G,
  EX dist0_2 : (List (List Int)),
  EX X : (Unit -> (state -> Prop)),
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g_2 n) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist0_2)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g_2) (n)) X) ”
  &&  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g_2)) dist dist0_2))
  **
  (  (EX dist1_2 : (List (List Int)),
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (FloydAdjacencyMatrix2Darray.state_model (dist1_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1_2))
  -*
  (EX dist1 : (List (List Int)),
  “ (FloydAdjacencyMatrix2Darray.floyd_shortest_matrix g dist1) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1)))

theorem proof_of_floyd_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_goal.floyd_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec := by
  change canonical_floyd_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec
  unfold canonical_floyd_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec
  intro g dist0 n dist
  unfold GraphMatrixFlat.store_graph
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

end SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_2Darray_proof_manual
