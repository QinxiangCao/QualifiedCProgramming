import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal
import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_proof_auto

import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_quicksort_lib
import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_swap_lib
import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_output_lib

set_option linter.unusedVariables false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000

namespace SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib SumLib KruskalUnionFind SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic MonadLib.StateRelMonad
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
attribute [local irreducible] UnionFindADT.UF

-- The private union-find representation and both public environments must agree on pointer size.
example (va : String → addr) (vt : String → c_object_type) :
    (SimpleC.EE.LLM_bench.Data_structures.union_find.union_find_owner_c_program.ProgramCEnv va vt).cenv_ptr_size =
      (union_find_def_h_program.ProgramCEnv va vt).cenv_ptr_size ∧
    (union_find_def_h_program.ProgramCEnv va vt).cenv_ptr_size =
      (kruskal_union_find_c_program.ProgramCEnv va vt).cenv_ptr_size := ⟨rfl, rfl⟩

theorem proof_of_swap_edge_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_entail_wit_1
  right
  intro n l_u l_v l_w u v w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
  change (naive_C_Rules.IntArray.full u n l_u)
  ** (naive_C_Rules.IntArray.full v n l_v)
  ** (naive_C_Rules.IntArray.full w n l_w)
|--
  (naive_C_Rules.IntArray.seg u (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_u)))
  ** (naive_C_Rules.IntArray.seg u j n ((@sublist Int) (j) (n) (l_u)))
  ** (naive_C_Rules.IntArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (naive_C_Rules.IntArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (naive_C_Rules.IntArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (naive_C_Rules.IntArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
  sep_apply (naive_C_Rules.IntArray.full_split_to_seg u j n l_u (by omega))
  sep_apply (naive_C_Rules.IntArray.full_split_to_seg v j n l_v (by omega))
  sep_apply (naive_C_Rules.IntArray.full_split_to_seg w j n l_w (by omega))
  entailer!

theorem proof_of_swap_edge_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_entail_wit_2
  right
  intro n l_u l_v l_w u v w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
  change (naive_C_Rules.IntArray.full u n l_u)
  ** (naive_C_Rules.IntArray.full v n l_v)
  ** (naive_C_Rules.IntArray.full w n l_w)
|--
  (naive_C_Rules.IntArray.seg u (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_u)))
  ** (naive_C_Rules.IntArray.seg u i n ((@sublist Int) (i) (n) (l_u)))
  ** (naive_C_Rules.IntArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (naive_C_Rules.IntArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (naive_C_Rules.IntArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (naive_C_Rules.IntArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
  sep_apply (naive_C_Rules.IntArray.full_split_to_seg u i n l_u (by omega))
  sep_apply (naive_C_Rules.IntArray.full_split_to_seg v i n l_v (by omega))
  sep_apply (naive_C_Rules.IntArray.full_split_to_seg w i n l_w (by omega))
  entailer!

theorem proof_of_swap_edge_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_return_wit_1
  right
  intro n l_u l_v l_w u v w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  change (naive_C_Rules.IntArray.seg w j n ((@replace_Znth Int) ((j - j)) ((Znth i l_w (0 : Int))) (((@sublist Int) (j) (n) (l_w)))))
  ** (naive_C_Rules.IntArray.full w j ((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_w)))))
  ** (naive_C_Rules.IntArray.seg v j n ((@replace_Znth Int) ((j - j)) ((Znth i l_v (0 : Int))) (((@sublist Int) (j) (n) (l_v)))))
  ** (naive_C_Rules.IntArray.full v j ((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_v)))))
  ** (naive_C_Rules.IntArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (naive_C_Rules.IntArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
|--
  (naive_C_Rules.IntArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (l_u)))))
  ** (naive_C_Rules.IntArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (l_v)))))
  ** (naive_C_Rules.IntArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (l_w)))))
  simp only [Int.sub_self]
  sep_apply (naive_C_Rules.IntArray.full_to_seg u j (replace_Znth i (Znth j l_u 0) (sublist 0 j l_u)))
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_full u 0 j n (replace_Znth i (Znth j l_u 0) (sublist 0 j l_u)) (replace_Znth 0 (Znth i l_u 0) (sublist j n l_u)) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_seg v j (replace_Znth i (Znth j l_v 0) (sublist 0 j l_v)))
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_full v 0 j n (replace_Znth i (Znth j l_v 0) (sublist 0 j l_v)) (replace_Znth 0 (Znth i l_v 0) (sublist j n l_v)) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_seg w j (replace_Znth i (Znth j l_w 0) (sublist 0 j l_w)))
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_full w 0 j n (replace_Znth i (Znth j l_w 0) (sublist 0 j l_w)) (replace_Znth 0 (Znth i l_w 0) (sublist j n l_w)) (by omega))
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  rw [split_replace_merge l_u i j n (Znth j l_u 0) (Znth i l_u 0) (by omega) PreH3 PreH4]
  rw [split_replace_merge l_v i j n (Znth j l_v 0) (Znth i l_v 0) (by omega) PreH3 PreH5]
  rw [split_replace_merge l_w i j n (Znth j l_w 0) (Znth i l_w 0) (by omega) PreH3 PreH6]
  entailer!

theorem proof_of_swap_edge_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_return_wit_2
  right
  intro n l_u l_v l_w u v w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  change (naive_C_Rules.IntArray.seg w i n ((@replace_Znth Int) ((i - i)) ((Znth j l_w (0 : Int))) (((@sublist Int) (i) (n) (l_w)))))
  ** (naive_C_Rules.IntArray.full w i ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_w)))))
  ** (naive_C_Rules.IntArray.seg v i n ((@replace_Znth Int) ((i - i)) ((Znth j l_v (0 : Int))) (((@sublist Int) (i) (n) (l_v)))))
  ** (naive_C_Rules.IntArray.full v i ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_v)))))
  ** (naive_C_Rules.IntArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (naive_C_Rules.IntArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
|--
  (naive_C_Rules.IntArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (l_u)))))
  ** (naive_C_Rules.IntArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (l_v)))))
  ** (naive_C_Rules.IntArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w (0 : Int))) (l_w)))))
  simp only [Int.sub_self]
  sep_apply (naive_C_Rules.IntArray.full_to_seg u i (replace_Znth j (Znth i l_u 0) (sublist 0 i l_u)))
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_full u 0 i n (replace_Znth j (Znth i l_u 0) (sublist 0 i l_u)) (replace_Znth 0 (Znth j l_u 0) (sublist i n l_u)) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_seg v i (replace_Znth j (Znth i l_v 0) (sublist 0 i l_v)))
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_full v 0 i n (replace_Znth j (Znth i l_v 0) (sublist 0 i l_v)) (replace_Znth 0 (Znth j l_v 0) (sublist i n l_v)) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_seg w i (replace_Znth j (Znth i l_w 0) (sublist 0 i l_w)))
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_full w 0 i n (replace_Znth j (Znth i l_w 0) (sublist 0 i l_w)) (replace_Znth 0 (Znth j l_w 0) (sublist i n l_w)) (by omega))
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  rw [split_replace_merge l_u j i n (Znth i l_u 0) (Znth j l_u 0) (by omega) PreH3 PreH4]
  rw [split_replace_merge l_v j i n (Znth i l_v 0) (Znth j l_v 0) (by omega) PreH3 PreH5]
  rw [split_replace_merge l_w j i n (Znth i l_w 0) (Znth j l_w 0) (by omega) PreH3 PreH6]
  rw [SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib.replace_Znth_comm l_u j i _ _ (by omega) (by omega) (by omega)]
  rw [SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib.replace_Znth_comm l_v j i _ _ (by omega) (by omega) (by omega)]
  rw [SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib.replace_Znth_comm l_w j i _ _ (by omega) (by omega) (by omega)]
  entailer!

theorem proof_of_swap_edge_return_wit_3 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_return_wit_3
  right
  intro n l_u l_v l_w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  change TT && emp 
|--
  “ (l_u = ((@replace_Znth Int) (i) ((Znth i l_u (0 : Int))) (((@replace_Znth Int) (i) ((Znth i l_u (0 : Int))) (l_u))))) ” &&
  “ (l_v = ((@replace_Znth Int) (i) ((Znth i l_v (0 : Int))) (((@replace_Znth Int) (i) ((Znth i l_v (0 : Int))) (l_v))))) ” &&
  “ (l_w = ((@replace_Znth Int) (i) ((Znth i l_w (0 : Int))) (((@replace_Znth Int) (i) ((Znth i l_w (0 : Int))) (l_w))))) ”
  &&  emp
  subst j
  simp only [replace_Znth_Znth]
  entailer!

theorem proof_of_swap_edge_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_1_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_1_pure
  left
  intro n l_u l_v l_w u v w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.seg u (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_u)))
  ** (naive_C_Rules.IntArray.seg u j n ((@sublist Int) (j) (n) (l_u)))
  ** (naive_C_Rules.IntArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (naive_C_Rules.IntArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (naive_C_Rules.IntArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (naive_C_Rules.IntArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth i l_u (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_u)) (0 : Int))) ” &&
  “ ((Znth j l_u (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_u)) (0 : Int))) ”
  have h1 := Znth_sublist 0 0 (i-0) j l_u (by omega) (by omega)
  have h2 := Znth_sublist 0 j (j-j) n l_u (by omega) (by omega)
  simp only [Int.sub_zero,Int.sub_self,Int.add_zero,Int.zero_add] at h1 h2
  simp only [Int.sub_zero,Int.sub_self,h1,h2]
  entailer!

theorem proof_of_swap_edge_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_2_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_2_pure
  left
  intro n l_u l_v l_w u v w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (naive_C_Rules.IntArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.seg v (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_v)))
  ** (naive_C_Rules.IntArray.seg v j n ((@sublist Int) (j) (n) (l_v)))
  ** (naive_C_Rules.IntArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (naive_C_Rules.IntArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth i l_v (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_v)) (0 : Int))) ” &&
  “ ((Znth j l_v (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_v)) (0 : Int))) ”
  have h1 := Znth_sublist 0 0 (i-0) j l_v (by omega) (by omega)
  have h2 := Znth_sublist 0 j (j-j) n l_v (by omega) (by omega)
  simp only [Int.sub_zero,Int.sub_self,Int.add_zero,Int.zero_add] at h1 h2
  simp only [Int.sub_zero,Int.sub_self,h1,h2]
  entailer!

theorem proof_of_swap_edge_partial_solve_wit_3_pure : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_3_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_3_pure
  left
  intro n l_u l_v l_w u v w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.seg v j n ((@replace_Znth Int) ((j - j)) ((Znth i l_v (0 : Int))) (((@sublist Int) (j) (n) (l_v)))))
  ** (naive_C_Rules.IntArray.full v j ((@replace_Znth Int) (i) ((Znth j l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_v)))))
  ** (naive_C_Rules.IntArray.seg u j n ((@replace_Znth Int) ((j - j)) ((Znth i l_u (0 : Int))) (((@sublist Int) (j) (n) (l_u)))))
  ** (naive_C_Rules.IntArray.full u j ((@replace_Znth Int) (i) ((Znth j l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (j) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.seg w (0 : Int) j ((@sublist Int) ((0 : Int)) (j) (l_w)))
  ** (naive_C_Rules.IntArray.seg w j n ((@sublist Int) (j) (n) (l_w)))
|--
  “ ((Znth i l_w (0 : Int)) = (Znth (i - (0 : Int)) ((@sublist Int) ((0 : Int)) (j) (l_w)) (0 : Int))) ” &&
  “ ((Znth j l_w (0 : Int)) = (Znth (j - j) ((@sublist Int) (j) (n) (l_w)) (0 : Int))) ”
  have h1 := Znth_sublist 0 0 (i-0) j l_w (by omega) (by omega)
  have h2 := Znth_sublist 0 j (j-j) n l_w (by omega) (by omega)
  simp only [Int.sub_zero,Int.sub_self,Int.add_zero,Int.zero_add] at h1 h2
  simp only [Int.sub_zero,Int.sub_self,h1,h2]
  entailer!

theorem proof_of_swap_edge_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_4_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_4_pure
  left
  intro n l_u l_v l_w u v w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.seg u (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_u)))
  ** (naive_C_Rules.IntArray.seg u i n ((@sublist Int) (i) (n) (l_u)))
  ** (naive_C_Rules.IntArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (naive_C_Rules.IntArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (naive_C_Rules.IntArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (naive_C_Rules.IntArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth j l_u (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_u)) (0 : Int))) ” &&
  “ ((Znth i l_u (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_u)) (0 : Int))) ”
  have h1 := Znth_sublist 0 0 (j-0) i l_u (by omega) (by omega)
  have h2 := Znth_sublist 0 i (i-i) n l_u (by omega) (by omega)
  simp only [Int.sub_zero,Int.sub_self,Int.add_zero,Int.zero_add] at h1 h2
  simp only [Int.sub_zero,Int.sub_self,h1,h2]
  entailer!

theorem proof_of_swap_edge_partial_solve_wit_5_pure : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_5_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_5_pure
  left
  intro n l_u l_v l_w u v w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (naive_C_Rules.IntArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.seg v (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_v)))
  ** (naive_C_Rules.IntArray.seg v i n ((@sublist Int) (i) (n) (l_v)))
  ** (naive_C_Rules.IntArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (naive_C_Rules.IntArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth j l_v (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_v)) (0 : Int))) ” &&
  “ ((Znth i l_v (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_v)) (0 : Int))) ”
  have h1 := Znth_sublist 0 0 (j-0) i l_v (by omega) (by omega)
  have h2 := Znth_sublist 0 i (i-i) n l_v (by omega) (by omega)
  simp only [Int.sub_zero,Int.sub_self,Int.add_zero,Int.zero_add] at h1 h2
  simp only [Int.sub_zero,Int.sub_self,h1,h2]
  entailer!

theorem proof_of_swap_edge_partial_solve_wit_6_pure : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_6_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.swap_edge_partial_solve_wit_6_pure
  left
  intro n l_u l_v l_w u v w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.seg v i n ((@replace_Znth Int) ((i - i)) ((Znth j l_v (0 : Int))) (((@sublist Int) (i) (n) (l_v)))))
  ** (naive_C_Rules.IntArray.full v i ((@replace_Znth Int) (j) ((Znth i l_v (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_v)))))
  ** (naive_C_Rules.IntArray.seg u i n ((@replace_Znth Int) ((i - i)) ((Znth j l_u (0 : Int))) (((@sublist Int) (i) (n) (l_u)))))
  ** (naive_C_Rules.IntArray.full u i ((@replace_Znth Int) (j) ((Znth i l_u (0 : Int))) (((@sublist Int) ((0 : Int)) (i) (l_u)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.seg w (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l_w)))
  ** (naive_C_Rules.IntArray.seg w i n ((@sublist Int) (i) (n) (l_w)))
|--
  “ ((Znth j l_w (0 : Int)) = (Znth (j - (0 : Int)) ((@sublist Int) ((0 : Int)) (i) (l_w)) (0 : Int))) ” &&
  “ ((Znth i l_w (0 : Int)) = (Znth (i - i) ((@sublist Int) (i) (n) (l_w)) (0 : Int))) ”
  have h1 := Znth_sublist 0 0 (j-0) i l_w (by omega) (by omega)
  have h2 := Znth_sublist 0 i (i-i) n l_w (by omega) (by omega)
  simp only [Int.sub_zero,Int.sub_self,Int.add_zero,Int.zero_add] at h1 h2
  simp only [Int.sub_zero,Int.sub_self,h1,h2]
  entailer!

theorem proof_of_partitionByWeight_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_entail_wit_1
  left
  intro orig_u orig_v orig_w edge_order l_u l_v l_w n u v w left right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "j" ) )) # Int |-> (left))
  ** ((( &( "i" ) )) # Int |-> (left))
  ** (naive_C_Rules.IntArray.full w n l_w)
  ** ((( &( "pivot_w" ) )) # Int |-> ((Znth right l_w (0 : Int))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (naive_C_Rules.IntArray.full u n l_u)
  ** (naive_C_Rules.IntArray.full v n l_v)
|--
  EX l_u1 : (List Int), EX l_v1 : (List Int), EX l_w1 : (List Int), EX edge_order1 : (List Int), EX pivot_w : Int, EX i : Int, EX j : Int,
  “ (pivot_w = (Znth right l_w (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (left <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < i)) -> ((Znth k l_w1 (0 : Int)) < pivot_w)) ” &&
  “ forall (k : Int), (((i <= k) ∧ (k < j)) -> (pivot_w <= (Znth k l_w1 (0 : Int)))) ” &&
  “ ((Znth right l_w1 (0 : Int)) = pivot_w) ”
  &&  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.full u n l_u1)
  ** (naive_C_Rules.IntArray.full v n l_v1)
  ** (naive_C_Rules.IntArray.full w n l_w1)
  have hperm : Permutation edge_order edge_order := List.Perm.refl _
  have hout : same_outside_edge_arrays_range l_u l_v l_w edge_order l_u l_v l_w edge_order left right := by
    intro k hk ho; exact ⟨rfl,rfl,rfl,rfl⟩
  have hlo : ∀ k:Int, left≤k ∧ k<left → Znth k l_w 0<Znth right l_w 0 := by intro k hk; omega
  have hhi : ∀ k:Int, left≤k ∧ k<left → Znth right l_w 0≤Znth k l_w 0 := by intro k hk; omega
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (Znth right l_w 0) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) left ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) left ?_
  entailer!

theorem proof_of_partitionByWeight_entail_wit_2_1 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_entail_wit_2_1
  left
  intro orig_u orig_v orig_w edge_order l_u l_v l_w n u v w left right l_u1 l_v1 l_w1 edge_order1 pivot_w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full u n ((@replace_Znth Int) (j) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_u1 (0 : Int))) (l_u1)))))
  ** (naive_C_Rules.IntArray.full v n ((@replace_Znth Int) (j) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_v1 (0 : Int))) (l_v1)))))
  ** (naive_C_Rules.IntArray.full w n ((@replace_Znth Int) (j) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l_w1 (0 : Int))) (l_w1)))))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
|--
  EX l_u1_2 : (List Int), EX l_v1_2 : (List Int), EX l_w1_2 : (List Int), EX edge_order1_2 : (List Int), EX pivot_w_2 : Int, EX i_2 : Int, EX j_2 : Int,
  “ (pivot_w_2 = (Znth right l_w (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (left <= i_2) ” &&
  “ (i_2 <= j_2) ” &&
  “ (j_2 <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < i_2)) -> ((Znth k l_w1_2 (0 : Int)) < pivot_w_2)) ” &&
  “ forall (k : Int), (((i_2 <= k) ∧ (k < j_2)) -> (pivot_w_2 <= (Znth k l_w1_2 (0 : Int)))) ” &&
  “ ((Znth right l_w1_2 (0 : Int)) = pivot_w_2) ”
  &&  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w_2))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (naive_C_Rules.IntArray.full u n l_u1_2)
  ** (naive_C_Rules.IntArray.full v n l_v1_2)
  ** (naive_C_Rules.IntArray.full w n l_w1_2)
  have hlen := PreH15.2.2.2.2.2.2.1
  have hord := edge_arrays_ordered_swap n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 i j PreH15 (by omega) (by omega)
  have hperm := PreH16.trans (swap_permutation edge_order1 i j (-1) (by omega) (by omega)).symm
  have hout := outside_swap l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right i j PreH17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hlo,hhi,hpivot⟩ := partition_scan_swap l_w1 left right pivot_w i j PreH9 ⟨PreH12,PreH13⟩ PreH5 (by omega) PreH4 PreH20 PreH18 PreH19
  refine Automation.exp_right_rule (CRules := SacContext.rules) (swap l_u1 i j 0) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (swap l_v1 i j 0) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (swap l_w1 i j 0) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (swap edge_order1 i j (-1)) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) pivot_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (i+1) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (j+1) ?_
  entailer!

theorem proof_of_partitionByWeight_entail_wit_2_2 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_entail_wit_2_2
  left
  intro orig_u orig_v orig_w edge_order l_u l_v l_w n u v w left right l_u1 l_v1 l_w1 edge_order1 pivot_w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full w n l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** (naive_C_Rules.IntArray.full u n l_u1)
  ** (naive_C_Rules.IntArray.full v n l_v1)
|--
  EX l_u1_2 : (List Int), EX l_v1_2 : (List Int), EX l_w1_2 : (List Int), EX edge_order1_2 : (List Int), EX pivot_w_2 : Int, EX i_2 : Int, EX j_2 : Int,
  “ (pivot_w_2 = (Znth right l_w (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (left <= i_2) ” &&
  “ (i_2 <= j_2) ” &&
  “ (j_2 <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left right) ” &&
  “ forall (k : Int), (((left <= k) ∧ (k < i_2)) -> ((Znth k l_w1_2 (0 : Int)) < pivot_w_2)) ” &&
  “ forall (k : Int), (((i_2 <= k) ∧ (k < j_2)) -> (pivot_w_2 <= (Znth k l_w1_2 (0 : Int)))) ” &&
  “ ((Znth right l_w1_2 (0 : Int)) = pivot_w_2) ”
  &&  ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w_2))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (naive_C_Rules.IntArray.full u n l_u1_2)
  ** (naive_C_Rules.IntArray.full v n l_v1_2)
  ** (naive_C_Rules.IntArray.full w n l_w1_2)
  have hband := partition_scan_step l_w1 pivot_w i j PreH1 PreH16
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) pivot_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) i ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (j+1) ?_
  entailer!

theorem proof_of_partitionByWeight_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_return_wit_1
  left
  intro orig_u orig_v orig_w edge_order l_u l_v l_w n u v w left right l_u1 l_v1 l_w1 edge_order1 pivot_w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  change (naive_C_Rules.IntArray.full u n ((@replace_Znth Int) (right) ((Znth i l_u1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_u1 (0 : Int))) (l_u1)))))
  ** (naive_C_Rules.IntArray.full v n ((@replace_Znth Int) (right) ((Znth i l_v1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_v1 (0 : Int))) (l_v1)))))
  ** (naive_C_Rules.IntArray.full w n ((@replace_Znth Int) (right) ((Znth i l_w1 (0 : Int))) (((@replace_Znth Int) (i) ((Znth right l_w1 (0 : Int))) (l_w1)))))
|--
  EX l_u1_2 : (List Int), EX l_v1_2 : (List Int), EX l_w1_2 : (List Int), EX edge_order1_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (left <= i) ” &&
  “ (i <= right) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_2 l_v1_2 l_w1_2 edge_order1_2 left right) ” &&
  “ (edge_arrays_partitioned_by_weight_at l_w1_2 left right i) ”
  &&  (naive_C_Rules.IntArray.full u n l_u1_2)
  ** (naive_C_Rules.IntArray.full v n l_v1_2)
  ** (naive_C_Rules.IntArray.full w n l_w1_2)
  have hj : j=right := by omega
  subst j
  have hlen := PreH14.2.2.2.2.2.2.1
  have hord := edge_arrays_ordered_swap n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 i right PreH14 (by omega) (by omega)
  have hperm := PreH15.trans (swap_permutation edge_order1 i right (-1) (by omega) (by omega)).symm
  have hout := outside_swap l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right i right PreH16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hpart := partition_finish_swap l_w1 left right pivot_w i PreH8 ⟨PreH11,PreH12⟩ (by omega) PreH19 PreH17 PreH18
  refine Automation.exp_right_rule (CRules := SacContext.rules) (swap l_u1 i right 0) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (swap l_v1 i right 0) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (swap l_w1 i right 0) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (swap edge_order1 i right (-1)) ?_
  entailer!

theorem proof_of_partitionByWeight_partial_solve_wit_3_pure : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_partial_solve_wit_3_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_partial_solve_wit_3_pure
  left
  intro orig_u orig_v orig_w edge_order l_u l_v l_w n u v w left right l_u1 l_v1 l_w1 edge_order1 pivot_w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full w n l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (naive_C_Rules.IntArray.full u n l_u1)
  ** (naive_C_Rules.IntArray.full v n l_v1)
|--
  “ (((@Zlength Int) (l_w1)) = n) ” &&
  “ (((@Zlength Int) (l_v1)) = n) ” &&
  “ (((@Zlength Int) (l_u1)) = n) ”
  have hu := PreH12.2.2.2.1
  have hv := PreH12.2.2.2.2.1
  have hw := PreH12.2.2.2.2.2.1
  entailer!

theorem proof_of_partitionByWeight_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_partial_solve_wit_4_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.partitionByWeight_partial_solve_wit_4_pure
  left
  intro orig_u orig_v orig_w edge_order l_u l_v l_w n u v w left right l_u1 l_v1 l_w1 edge_order1 pivot_w i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "pivot_w" ) )) # Int |-> (pivot_w))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.full u n l_u1)
  ** (naive_C_Rules.IntArray.full v n l_v1)
  ** (naive_C_Rules.IntArray.full w n l_w1)
|--
  “ (((@Zlength Int) (l_w1)) = n) ” &&
  “ (((@Zlength Int) (l_v1)) = n) ” &&
  “ (((@Zlength Int) (l_u1)) = n) ”
  have hu := PreH11.2.2.2.1
  have hv := PreH11.2.2.2.2.1
  have hw := PreH11.2.2.2.2.2.1
  entailer!

theorem proof_of_quickByWeightRange_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.quickByWeightRange_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.quickByWeightRange_return_wit_1
  left
  intro orig_u orig_v orig_w edge_order l_u l_v l_w n u v w left right retval l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 l_u1_3 l_v1_3 l_w1_3 edge_order1_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.IntArray.full u n l_u1_3)
  ** (naive_C_Rules.IntArray.full v n l_v1_3)
  ** (naive_C_Rules.IntArray.full w n l_w1_3)
|--
  EX l_u1_4 : (List Int), EX l_v1_4 : (List Int), EX l_w1_4 : (List Int), EX edge_order1_4 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1_4 l_v1_4 l_w1_4 edge_order1_4) ” &&
  “ (Permutation edge_order edge_order1_4) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1_4 l_v1_4 l_w1_4 edge_order1_4 left right) ” &&
  “ (edge_arrays_range_sorted_by_weight l_w1_4 left right) ”
  &&  (naive_C_Rules.IntArray.full u n l_u1_4)
  ** (naive_C_Rules.IntArray.full v n l_v1_4)
  ** (naive_C_Rules.IntArray.full w n l_w1_4)
  have hperm := PreH18.trans (PreH10.trans PreH4)
  have hout := outside_trans l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 l_u1_3 l_v1_3 l_w1_3 edge_order1_3 left right retval ⟨PreH15,PreH16⟩ PreH19 PreH11 PreH5
  have hsort := range_sorted_join n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 l_u1_2 l_v1_2 l_w1_2 edge_order1_2 l_u1_3 l_v1_3 l_w1_3 edge_order1_3 left right retval PreH17 PreH9 PreH3 PreH11 PreH5 PreH12 PreH6 PreH20 PreH24 PreH26
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u1_3 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v1_3 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w1_3 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order1_3 ?_
  entailer!

theorem proof_of_quickByWeightRange_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.quickByWeightRange_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.quickByWeightRange_return_wit_2
  left
  intro orig_u orig_v orig_w edge_order l_u l_v l_w n u v w left right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
  change (naive_C_Rules.IntArray.full u n l_u)
  ** (naive_C_Rules.IntArray.full v n l_v)
  ** (naive_C_Rules.IntArray.full w n l_w)
|--
  EX l_u1 : (List Int), EX l_v1 : (List Int), EX l_w1 : (List Int), EX edge_order1 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (edge_arrays_ordered_by n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ” &&
  “ (same_outside_edge_arrays_range l_u l_v l_w edge_order l_u1 l_v1 l_w1 edge_order1 left right) ” &&
  “ (edge_arrays_range_sorted_by_weight l_w1 left right) ”
  &&  (naive_C_Rules.IntArray.full u n l_u1)
  ** (naive_C_Rules.IntArray.full v n l_v1)
  ** (naive_C_Rules.IntArray.full w n l_w1)
  have hperm : Permutation edge_order edge_order := List.Perm.refl _
  have hout : same_outside_edge_arrays_range l_u l_v l_w edge_order l_u l_v l_w edge_order left right := by
    intro k hk ho; exact ⟨rfl,rfl,rfl,rfl⟩
  have hsort := range_sorted_vacuous l_w left right PreH1
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order ?_
  entailer!

theorem proof_of_quickByWeight_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.quickByWeight_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.quickByWeight_return_wit_1
  left
  intro orig_u orig_v orig_w edge_order l_u l_v l_w u v w n l_u1 l_v1 l_w1 edge_order1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  change (naive_C_Rules.IntArray.full u n l_u1)
  ** (naive_C_Rules.IntArray.full v n l_v1)
  ** (naive_C_Rules.IntArray.full w n l_w1)
|--
  EX l_u1_2 : (List Int), EX l_v1_2 : (List Int), EX l_w1_2 : (List Int), EX edge_order1_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u1_2 l_v1_2 l_w1_2 edge_order1_2) ” &&
  “ (Permutation edge_order edge_order1_2) ”
  &&  (naive_C_Rules.IntArray.full u n l_u1_2)
  ** (naive_C_Rules.IntArray.full v n l_v1_2)
  ** (naive_C_Rules.IntArray.full w n l_w1_2)
  have hsorted : after_sorted_edge_of_input n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1 :=
    ⟨PreH3,sorted_full_range l_w1 edge_order1 n PreH3.2.2.2.2.2.2.1 PreH6⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order1 ?_
  entailer!

theorem proof_of_quickByWeight_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.quickByWeight_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.quickByWeight_return_wit_2
  left
  intro orig_u orig_v orig_w edge_order l_u l_v l_w u v w n PreH1 PreH2 PreH3 PreH4
  change (naive_C_Rules.IntArray.full u n l_u)
  ** (naive_C_Rules.IntArray.full v n l_v)
  ** (naive_C_Rules.IntArray.full w n l_w)
|--
  EX l_u1 : (List Int), EX l_v1 : (List Int), EX l_w1 : (List Int), EX edge_order1 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (after_sorted_edge_of_input n orig_u orig_v orig_w l_u1 l_v1 l_w1 edge_order1) ” &&
  “ (Permutation edge_order edge_order1) ”
  &&  (naive_C_Rules.IntArray.full u n l_u1)
  ** (naive_C_Rules.IntArray.full v n l_v1)
  ** (naive_C_Rules.IntArray.full w n l_w1)
  have hperm : Permutation edge_order edge_order := List.Perm.refl _
  have hlen := PreH4.2.2.2.2.2.2.1
  have hsorted : after_sorted_edge_of_input n orig_u orig_v orig_w l_u l_v l_w edge_order :=
    ⟨PreH4,by intro i j hij hj; omega⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order ?_
  entailer!

theorem proof_of_kruskal_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_1
  left
  intro orig_u orig_v orig_w g X u v w n m l_u1 l_v1 l_w1 edge_order1 retval repr_of retval_2 retval_3 retval_4 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "chosen" ) )) # Int |-> ((0 : Int)))
  ** (naive_C_Rules.IntArray.undef_full retval_4 (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (retval_4))
  ** (naive_C_Rules.IntArray.undef_full retval_3 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (retval_3))
  ** (naive_C_Rules.IntArray.undef_full retval_2 (n - 1))
  ** ((( &( "out_u" ) )) # Ptr |-> (retval_2))
  ** (UF retval n repr_of)
  ** ((( &( "uf" ) )) # Ptr |-> (retval))
  ** (naive_C_Rules.IntArray.full u m l_u1)
  ** (naive_C_Rules.IntArray.full v m l_v1)
  ** (naive_C_Rules.IntArray.full w m l_w1)
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  EX l_u : (List Int), EX l_v : (List Int), EX l_w : (List Int), EX edge_order : (List Int), EX l_out_u : (List Int), EX l_out_v : (List Int), EX l_out_w : (List Int), EX s : St, EX repr_of_2 : (Int -> Int), EX i : Int, EX chosen : Int, EX uf : Int, EX out_u : Int, EX out_v : Int, EX out_w : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u l_v l_w edge_order) ” &&
  “ (kruskal_scan_state g edge_order i chosen s) ” &&
  “ (kruskal_scan_phase g s chosen) ” &&
  “ (union_find_connectivity_matches_state g s repr_of_2) ” &&
  “ (output_prefix_matches_state g chosen l_out_u l_out_v l_out_w s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of_2)
  ** (naive_C_Rules.IntArray.full u m l_u)
  ** (naive_C_Rules.IntArray.full v m l_v)
  ** (naive_C_Rules.IntArray.full w m l_w)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
  obtain ⟨hscan,hconn,hout⟩ := initial_scan (order:=edge_order1) PreH7 PreH11 PreH12
  have hphase := hscan.2.1
  have hconn' : union_find_connectivity_matches_state g (initSt g) repr_of := by
    intro a b ha hb
    rw [PreH2 a (SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib.array_graph_vertex_range PreH11 ha),
      PreH2 b (SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib.array_graph_vertex_range PreH11 hb)]
    exact hconn a b ha hb
  have hsafe : safeExec (kruskal_state_is (initSt g)) (KruskalProg g) X := PreH14
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) ([]:List Int) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) ([]:List Int) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) ([]:List Int) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (initSt g) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) repr_of ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) 0 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) 0 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) retval ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) retval_2 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) retval_3 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) retval_4 ?_
  entailer_pure
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg retval_2 (n-1))
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg retval_3 (n-1))
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg retval_4 (n-1))
  sep_apply_right (naive_C_Rules.IntArray.seg_empty retval_2 0 0).2
  sep_apply_right (naive_C_Rules.IntArray.seg_empty retval_3 0 0).2
  sep_apply_right (naive_C_Rules.IntArray.seg_empty retval_4 0 0).2
  entailer!

theorem proof_of_kruskal_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_2
  left
  intro orig_u orig_v orig_w g X u v w n m l_u l_v l_w edge_order l_out_u l_out_v l_out_w s repr_of i chosen uf out_u out_v out_w retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (UF uf n repr_of)
  ** (naive_C_Rules.IntArray.full w m l_w)
  ** (naive_C_Rules.IntArray.full v m l_v)
  ** (naive_C_Rules.IntArray.full u m l_u)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX s_2 : St, EX repr_of_2 : (Int -> Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (chosen < (n - 1)) ” &&
  “ ((Znth i l_u (0 : Int)) = (Znth i l_u_2 (0 : Int))) ” &&
  “ ((Znth i l_v (0 : Int)) = (Znth i l_v_2 (0 : Int))) ” &&
  “ ((Znth i l_w (0 : Int)) = (Znth i l_w_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth i l_u (0 : Int))) ” &&
  “ ((Znth i l_u (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth i l_v (0 : Int))) ” &&
  “ ((Znth i l_v (0 : Int)) < n) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < n) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < n) ” &&
  “ (retval = (repr_of_2 ((Znth i l_u (0 : Int))))) ” &&
  “ (retval_2 = (repr_of_2 ((Znth i l_v (0 : Int))))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 i chosen s_2) ” &&
  “ (kruskal_scan_phase g s_2 chosen) ” &&
  “ (union_find_connectivity_matches_state g s_2 repr_of_2) ” &&
  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_2)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of_2)
  ** (naive_C_Rules.IntArray.full u m l_u_2)
  ** (naive_C_Rules.IntArray.full v m l_v_2)
  ** (naive_C_Rules.IntArray.full w m l_w_2)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u_2)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v_2)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w_2)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
  have hf := sorted_edge_facts PreH17 PreH19 PreH18.1 ⟨PreH9,PreH8⟩
  have hu := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib.array_graph_vertex_range PreH17 (GraphLib.step_vvalid1 g _ _ _ hf.2.1)
  have hv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib.array_graph_vertex_range PreH17 (GraphLib.step_vvalid2 g _ _ _ hf.2.1)
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) s ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) repr_of ?_
  entailer!

theorem proof_of_kruskal_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_3
  left
  intro orig_u orig_v orig_w g X u v w n m l_u l_v l_w edge_order l_out_u l_out_v l_out_w s repr_of i chosen edge_u edge_v edge_w root_u root_v uf out_u out_v out_w repr_of1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (UF uf n repr_of1)
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) (chosen + 1) (l_out_w ++ (edge_w :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out_w (chosen + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) (chosen + 1) (l_out_v ++ (edge_v :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out_v (chosen + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) (chosen + 1) (l_out_u ++ (edge_u :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out_u (chosen + 1) (n - 1))
  ** (naive_C_Rules.IntArray.full u m l_u)
  ** (naive_C_Rules.IntArray.full v m l_v)
  ** (naive_C_Rules.IntArray.full w m l_w)
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX l_out_u1 : (List Int), EX l_out_v1 : (List Int), EX l_out_w1 : (List Int), EX s_2 : St, EX s_next : St, EX repr_of_2 : (Int -> Int), EX repr_of1_2 : (Int -> Int), EX e : Int,
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (1 <= (chosen + 1)) ” &&
  “ ((chosen + 1) <= (n - 1)) ” &&
  “ (root_u ≠ root_v) ” &&
  “ (edge_u = (Znth i l_u_2 (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v_2 (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w_2 (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (root_u = (repr_of_2 (edge_u))) ” &&
  “ (root_v = (repr_of_2 (edge_v))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 i ((chosen + 1) - 1) s_2) ” &&
  “ (kruskal_scan_phase g s_2 ((chosen + 1) - 1)) ” &&
  “ (union_find_connectivity_matches_state g s_2 repr_of_2) ” &&
  “ (output_prefix_matches_state g ((chosen + 1) - 1) l_out_u_2 l_out_v_2 l_out_w_2 s_2) ” &&
  “ (uf_different_class repr_of_2 edge_u edge_v) ” &&
  “ (selected_edge_is_min_edge g edge_order_2 i s_2 e) ” &&
  “ (selected_edge_pair g e edge_u edge_v) ” &&
  “ (selected_edge_add_to_mst s_2 s_next edge_u edge_v e) ” &&
  “ (uf_merge n repr_of_2 edge_u edge_v repr_of1_2) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) (chosen + 1) s_next) ” &&
  “ (kruskal_scan_phase g s_next (chosen + 1)) ” &&
  “ (union_find_connectivity_matches_state g s_next repr_of1_2) ” &&
  “ (output_prefix_matches_state g (chosen + 1) l_out_u1 l_out_v1 l_out_w1 s_next) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_next)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of1_2)
  ** (naive_C_Rules.IntArray.full u m l_u_2)
  ** (naive_C_Rules.IntArray.full v m l_v_2)
  ** (naive_C_Rules.IntArray.full w m l_w_2)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) (chosen + 1) l_out_u1)
  ** (naive_C_Rules.IntArray.undef_seg out_u (chosen + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) (chosen + 1) l_out_v1)
  ** (naive_C_Rules.IntArray.undef_seg out_v (chosen + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) (chosen + 1) l_out_w1)
  ** (naive_C_Rules.IntArray.undef_seg out_w (chosen + 1) (n - 1))
  have hne : repr_of (Znth i l_u 0)≠repr_of (Znth i l_v 0) := by
    rw [←PreH8,←PreH9,←PreH19,←PreH20]; exact PreH2
  obtain ⟨hsel,hpair,hw⟩ := selected_sorted_edge PreH25 PreH27 PreH26.1 PreH28 PreH30 hne ⟨PreH3,PreH4⟩
  have hpair' : selected_edge_pair g (Znth i edge_order (-1)) edge_u edge_v := by simpa only [PreH8,PreH9] using hpair
  have hw' : GraphLib.weight g (Znth i edge_order (-1))=some edge_w := by simpa only [PreH10] using hw
  have hvc := array_vertex_count PreH25
  have hec := array_edge_count PreH25
  obtain ⟨hadd,hscan⟩ := selected_transition PreH26 PreH28 hsel hpair' (by omega) (by omega)
  have hphase := hscan.2.1
  have hconn := uf_add_connectivity PreH25 PreH28.2.2.2.2.1.2.2.1 PreH28.2.2.2.2.1.2.2.2 PreH30 PreH1 hpair' hadd
  have hout := output_append PreH31 hadd PreH28.2.2.2.2.1.2.2.1 hw'
  have hsafe := safe_selected_step hsel.2.2 hpair' hadd PreH32
  have hdiff : uf_different_class repr_of edge_u edge_v := by change repr_of edge_u≠repr_of edge_v; rw [←PreH19,←PreH20]; exact PreH2
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (l_out_u++[edge_u]) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (l_out_v++[edge_v]) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (l_out_w++[edge_w]) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) s ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (next_state s edge_u edge_v (Znth i edge_order (-1))) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) repr_of ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) repr_of1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (Znth i edge_order (-1)) ?_
  simp only [show chosen+1-1=chosen by omega]
  entailer!

theorem proof_of_kruskal_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_4
  left
  intro orig_u orig_v orig_w g X u v w n m l_u l_v l_w edge_order l_out_u l_out_v l_out_w s repr_of i chosen edge_u edge_v edge_w root_u root_v uf out_u out_v out_w PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (UF uf n repr_of)
  ** (naive_C_Rules.IntArray.full u m l_u)
  ** (naive_C_Rules.IntArray.full v m l_v)
  ** (naive_C_Rules.IntArray.full w m l_w)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX s_2 : St, EX repr_of_2 : (Int -> Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (root_u = root_v) ” &&
  “ (edge_u = (Znth i l_u_2 (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v_2 (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w_2 (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (root_u = (repr_of_2 (edge_u))) ” &&
  “ (root_v = (repr_of_2 (edge_v))) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 i chosen s_2) ” &&
  “ (kruskal_scan_phase g s_2 chosen) ” &&
  “ (union_find_connectivity_matches_state g s_2 repr_of_2) ” &&
  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_2) ” &&
  “ (uf_same_class repr_of_2 edge_u edge_v) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) chosen s_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_2)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of_2)
  ** (naive_C_Rules.IntArray.full u m l_u_2)
  ** (naive_C_Rules.IntArray.full v m l_v_2)
  ** (naive_C_Rules.IntArray.full w m l_w_2)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u_2)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v_2)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w_2)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
  have hsame : repr_of (Znth i l_u 0)=repr_of (Znth i l_v 0) := by
    rw [←PreH7,←PreH8,←PreH18,←PreH19]; exact PreH1
  have hscan := scanned_prefix_extend PreH24 PreH26 PreH25.1 PreH27 PreH29 hsame ⟨PreH2,PreH3⟩
  have hclass : uf_same_class repr_of edge_u edge_v := by change repr_of edge_u=repr_of edge_v; rw [←PreH18,←PreH19]; exact PreH1
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) s ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) repr_of ?_
  entailer!

theorem proof_of_kruskal_entail_wit_5_1 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_5_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_5_1
  left
  intro orig_u orig_v orig_w g X u v w n m l_u l_v l_w edge_order l_out_u l_out_v l_out_w l_out_u1 l_out_v1 l_out_w1 s s_next repr_of repr_of1 e i chosen root_u root_v edge_u edge_v edge_w uf out_u out_v out_w PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (UF uf n repr_of1)
  ** (naive_C_Rules.IntArray.full u m l_u)
  ** (naive_C_Rules.IntArray.full v m l_v)
  ** (naive_C_Rules.IntArray.full w m l_w)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u1)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v1)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w1)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX s_after : St, EX repr_of_after : (Int -> Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (edge_u = (Znth i l_u_2 (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v_2 (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w_2 (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) chosen s_after) ” &&
  “ (kruskal_scan_phase g s_after chosen) ” &&
  “ (union_find_connectivity_matches_state g s_after repr_of_after) ” &&
  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_after) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of_after)
  ** (naive_C_Rules.IntArray.full u m l_u_2)
  ** (naive_C_Rules.IntArray.full v m l_v_2)
  ** (naive_C_Rules.IntArray.full w m l_w_2)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u_2)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v_2)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w_2)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_u1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_v1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_w1 ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) s_next ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) repr_of1 ?_
  entailer!

theorem proof_of_kruskal_entail_wit_5_2 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_5_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_5_2
  left
  intro orig_u orig_v orig_w g X u v w n m l_u l_v l_w edge_order l_out_u l_out_v l_out_w s repr_of i chosen root_u root_v edge_u edge_v edge_w uf out_u out_v out_w PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (UF uf n repr_of)
  ** (naive_C_Rules.IntArray.full u m l_u)
  ** (naive_C_Rules.IntArray.full v m l_v)
  ** (naive_C_Rules.IntArray.full w m l_w)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX s_after : St, EX repr_of_after : (Int -> Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ ((0 : Int) <= chosen) ” &&
  “ (chosen <= (n - 1)) ” &&
  “ (edge_u = (Znth i l_u_2 (0 : Int))) ” &&
  “ (edge_v = (Znth i l_v_2 (0 : Int))) ” &&
  “ (edge_w = (Znth i l_w_2 (0 : Int))) ” &&
  “ ((0 : Int) <= edge_u) ” &&
  “ (edge_u < n) ” &&
  “ ((0 : Int) <= edge_v) ” &&
  “ (edge_v < n) ” &&
  “ ((0 : Int) <= root_u) ” &&
  “ (root_u < n) ” &&
  “ ((0 : Int) <= root_v) ” &&
  “ (root_v < n) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 (i + 1) chosen s_after) ” &&
  “ (kruskal_scan_phase g s_after chosen) ” &&
  “ (union_find_connectivity_matches_state g s_after repr_of_after) ” &&
  “ (output_prefix_matches_state g chosen l_out_u_2 l_out_v_2 l_out_w_2 s_after) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s_after)) (KruskalProg (g)) X) ”
  &&  (UF uf n repr_of_after)
  ** (naive_C_Rules.IntArray.full u m l_u_2)
  ** (naive_C_Rules.IntArray.full v m l_v_2)
  ** (naive_C_Rules.IntArray.full w m l_w_2)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u_2)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v_2)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w_2)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) s ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) repr_of ?_
  entailer!

theorem proof_of_kruskal_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_entail_wit_6
  left
  intro orig_u orig_v orig_w g X u v w n m l_u l_v l_w edge_order l_out_u l_out_v l_out_w s_after repr_of_after i chosen edge_u edge_v edge_w root_u root_v uf out_u out_v out_w PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of_after)
  ** (naive_C_Rules.IntArray.full u m l_u)
  ** (naive_C_Rules.IntArray.full v m l_v)
  ** (naive_C_Rules.IntArray.full w m l_w)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX l_out_u_2 : (List Int), EX l_out_v_2 : (List Int), EX l_out_w_2 : (List Int), EX s : St, EX repr_of : (Int -> Int), EX i_2 : Int, EX chosen_2 : Int, EX uf_2 : Int, EX out_u_2 : Int, EX out_v_2 : Int, EX out_w_2 : Int,
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= m) ” &&
  “ ((0 : Int) <= chosen_2) ” &&
  “ (chosen_2 <= (n - 1)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (m < INT_MAX) ” &&
  “ (array_graph n m orig_u orig_v orig_w g) ” &&
  “ (KruskalEnv g) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_scan_state g edge_order_2 i_2 chosen_2 s) ” &&
  “ (kruskal_scan_phase g s chosen_2) ” &&
  “ (union_find_connectivity_matches_state g s repr_of) ” &&
  “ (output_prefix_matches_state g chosen_2 l_out_u_2 l_out_v_2 l_out_w_2 s) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_is (s)) (KruskalProg (g)) X) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen_2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf_2))
  ** (UF uf_2 n repr_of)
  ** (naive_C_Rules.IntArray.full u m l_u_2)
  ** (naive_C_Rules.IntArray.full v m l_v_2)
  ** (naive_C_Rules.IntArray.full w m l_w_2)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u_2))
  ** (naive_C_Rules.IntArray.seg out_u_2 (0 : Int) chosen_2 l_out_u_2)
  ** (naive_C_Rules.IntArray.undef_seg out_u_2 chosen_2 (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v_2))
  ** (naive_C_Rules.IntArray.seg out_v_2 (0 : Int) chosen_2 l_out_v_2)
  ** (naive_C_Rules.IntArray.undef_seg out_v_2 chosen_2 (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w_2))
  ** (naive_C_Rules.IntArray.seg out_w_2 (0 : Int) chosen_2 l_out_w_2)
  ** (naive_C_Rules.IntArray.undef_seg out_w_2 chosen_2 (n - 1))
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) s_after ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) repr_of_after ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) (i+1) ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) chosen ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) uf ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) out_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) out_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) out_w ?_
  entailer!

theorem proof_of_kruskal_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_return_wit_1
  left
  intro orig_u orig_v orig_w g X u v w n m l_u l_v l_w edge_order l_out_u l_out_v l_out_w s repr_of i chosen out_u out_v out_w retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((&((retval # "mst_tree")  ->ₛ "ru")) # Ptr |-> (out_u))
  ** ((&((retval # "mst_tree")  ->ₛ "rv")) # Ptr |-> (out_v))
  ** ((&((retval # "mst_tree")  ->ₛ "rw")) # Ptr |-> (out_w))
  ** (naive_C_Rules.IntArray.full u m l_u)
  ** (naive_C_Rules.IntArray.full v m l_v)
  ** (naive_C_Rules.IntArray.full w m l_w)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX lru : (List Int), EX lrv : (List Int), EX lrw : (List Int), EX rg : G, EX retval_ru : Int, EX retval_rv : Int, EX retval_rw : Int,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_result_graph_matches_array lru lrv lrw g rg) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full u m l_u_2)
  ** (naive_C_Rules.IntArray.full v m l_v_2)
  ** (naive_C_Rules.IntArray.full w m l_w_2)
  ** ((&((retval # "mst_tree")  ->ₛ "ru")) # Ptr |-> (retval_ru))
  ** (naive_C_Rules.IntArray.full retval_ru (n - 1) lru)
  ** ((&((retval # "mst_tree")  ->ₛ "rv")) # Ptr |-> (retval_rv))
  ** (naive_C_Rules.IntArray.full retval_rv (n - 1) lrv)
  ** ((&((retval # "mst_tree")  ->ₛ "rw")) # Ptr |-> (retval_rw))
  ** (naive_C_Rules.IntArray.full retval_rw (n - 1) lrw)
  have hc : chosen=n-1 := exhausted_scan_complete PreH11 PreH13 PreH14 PreH2
  have hv := array_vertex_count PreH11
  have hout := completed_output PreH17 (by omega)
  have hsafe := safe_complete_return PreH15 (by omega) PreH18
  have hret : safeExec (kruskal_state_graph_matches s.graph_in_state) (ret ()) X := by
    obtain ⟨s0,hs0,hr⟩ := hsafe
    exact ⟨s0,congrArg (fun a:St => a.graph_in_state) hs0,hr⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) s.graph_in_state ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) out_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) out_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) out_w ?_
  entailer_pure
  rw [hc]
  sep_apply (((naive_C_Rules.toContext.logic_equiv_derivable1 _ _).mp (naive_C_Rules.IntArray.undef_seg_empty out_u (n-1))).1)
  sep_apply (naive_C_Rules.IntArray.seg_to_full out_u 0 (n-1) l_out_u)
  sep_apply (((naive_C_Rules.toContext.logic_equiv_derivable1 _ _).mp (naive_C_Rules.IntArray.undef_seg_empty out_v (n-1))).1)
  sep_apply (naive_C_Rules.IntArray.seg_to_full out_v 0 (n-1) l_out_v)
  sep_apply (((naive_C_Rules.toContext.logic_equiv_derivable1 _ _).mp (naive_C_Rules.IntArray.undef_seg_empty out_w (n-1))).1)
  sep_apply (naive_C_Rules.IntArray.seg_to_full out_w 0 (n-1) l_out_w)
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  entailer!

theorem proof_of_kruskal_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_return_wit_2
  left
  intro orig_u orig_v orig_w g X u v w n m l_u l_v l_w edge_order l_out_u l_out_v l_out_w s repr_of i chosen out_u out_v out_w retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((&((retval # "mst_tree")  ->ₛ "ru")) # Ptr |-> (out_u))
  ** ((&((retval # "mst_tree")  ->ₛ "rv")) # Ptr |-> (out_v))
  ** ((&((retval # "mst_tree")  ->ₛ "rw")) # Ptr |-> (out_w))
  ** (naive_C_Rules.IntArray.full u m l_u)
  ** (naive_C_Rules.IntArray.full v m l_v)
  ** (naive_C_Rules.IntArray.full w m l_w)
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u)
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v)
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w)
|--
  EX l_u_2 : (List Int), EX l_v_2 : (List Int), EX l_w_2 : (List Int), EX edge_order_2 : (List Int), EX lru : (List Int), EX lrv : (List Int), EX lrw : (List Int), EX rg : G, EX retval_ru : Int, EX retval_rv : Int, EX retval_rw : Int,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (kruskal_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (after_sorted_edge_of_input m orig_u orig_v orig_w l_u_2 l_v_2 l_w_2 edge_order_2) ” &&
  “ (kruskal_result_graph_matches_array lru lrv lrw g rg) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full u m l_u_2)
  ** (naive_C_Rules.IntArray.full v m l_v_2)
  ** (naive_C_Rules.IntArray.full w m l_w_2)
  ** ((&((retval # "mst_tree")  ->ₛ "ru")) # Ptr |-> (retval_ru))
  ** (naive_C_Rules.IntArray.full retval_ru (n - 1) lru)
  ** ((&((retval # "mst_tree")  ->ₛ "rv")) # Ptr |-> (retval_rv))
  ** (naive_C_Rules.IntArray.full retval_rv (n - 1) lrv)
  ** ((&((retval # "mst_tree")  ->ₛ "rw")) # Ptr |-> (retval_rw))
  ** (naive_C_Rules.IntArray.full retval_rw (n - 1) lrw)
  have hc : chosen=n-1 := by omega
  have hv := array_vertex_count PreH12
  have hout := completed_output PreH18 (by omega)
  have hsafe := safe_complete_return PreH16 (by omega) PreH19
  have hret : safeExec (kruskal_state_graph_matches s.graph_in_state) (ret ()) X := by
    obtain ⟨s0,hs0,hr⟩ := hsafe
    exact ⟨s0,congrArg (fun a:St => a.graph_in_state) hs0,hr⟩
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) edge_order ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) l_out_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) s.graph_in_state ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) out_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) out_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) out_w ?_
  entailer_pure
  rw [hc]
  sep_apply (naive_C_Rules.IntArray.seg_to_full out_u 0 (n-1) l_out_u)
  sep_apply (naive_C_Rules.IntArray.seg_to_full out_v 0 (n-1) l_out_v)
  sep_apply (naive_C_Rules.IntArray.seg_to_full out_w 0 (n-1) l_out_w)
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  entailer!

theorem proof_of_kruskal_partial_solve_wit_9_pure : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_partial_solve_wit_9_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_partial_solve_wit_9_pure
  left
  intro orig_u orig_v orig_w g X u v w n m l_u l_v l_w edge_order l_out_u l_out_v l_out_w s repr_of i chosen uf out_u out_v out_w PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "root_u" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full w m l_w)
  ** ((( &( "edge_w" ) )) # Int |-> ((Znth i l_w (0 : Int))))
  ** (naive_C_Rules.IntArray.full v m l_v)
  ** ((( &( "edge_v" ) )) # Int |-> ((Znth i l_v (0 : Int))))
  ** (naive_C_Rules.IntArray.full u m l_u)
  ** ((( &( "edge_u" ) )) # Int |-> ((Znth i l_u (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** (UF uf n repr_of)
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
|--
  “ ((Znth i l_u (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth i l_u (0 : Int))) ”
  have hf := sorted_edge_facts PreH11 PreH13 PreH12.1 ⟨PreH3,PreH2⟩
  have hb := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib.array_graph_vertex_range PreH11 (GraphLib.step_vvalid1 g _ _ _ hf.2.1)
  entailer!

theorem proof_of_kruskal_partial_solve_wit_10_pure : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_partial_solve_wit_10_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_partial_solve_wit_10_pure
  left
  intro orig_u orig_v orig_w g X u v w n m l_u l_v l_w edge_order l_out_u l_out_v l_out_w s repr_of i chosen uf out_u out_v out_w retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "root_v" ) )) # Int |->_)
  ** (UF uf n repr_of)
  ** ((( &( "root_u" ) )) # Int |-> (retval))
  ** (naive_C_Rules.IntArray.full w m l_w)
  ** ((( &( "edge_w" ) )) # Int |-> ((Znth i l_w (0 : Int))))
  ** (naive_C_Rules.IntArray.full v m l_v)
  ** ((( &( "edge_v" ) )) # Int |-> ((Znth i l_v (0 : Int))))
  ** (naive_C_Rules.IntArray.full u m l_u)
  ** ((( &( "edge_u" ) )) # Int |-> ((Znth i l_u (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "chosen" ) )) # Int |-> (chosen))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "u" ) )) # Ptr |-> (u))
  ** ((( &( "v" ) )) # Ptr |-> (v))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "uf" ) )) # Ptr |-> (uf))
  ** ((( &( "out_u" ) )) # Ptr |-> (out_u))
  ** (naive_C_Rules.IntArray.seg out_u (0 : Int) chosen l_out_u)
  ** (naive_C_Rules.IntArray.undef_seg out_u chosen (n - 1))
  ** ((( &( "out_v" ) )) # Ptr |-> (out_v))
  ** (naive_C_Rules.IntArray.seg out_v (0 : Int) chosen l_out_v)
  ** (naive_C_Rules.IntArray.undef_seg out_v chosen (n - 1))
  ** ((( &( "out_w" ) )) # Ptr |-> (out_w))
  ** (naive_C_Rules.IntArray.seg out_w (0 : Int) chosen l_out_w)
  ** (naive_C_Rules.IntArray.undef_seg out_w chosen (n - 1))
|--
  “ ((Znth i l_v (0 : Int)) < n) ” &&
  “ ((0 : Int) <= (Znth i l_v (0 : Int))) ”
  have hf := sorted_edge_facts PreH14 PreH16 PreH15.1 ⟨PreH6,PreH5⟩
  have hb := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib.array_graph_vertex_range PreH14 (GraphLib.step_vvalid2 g _ _ _ hf.2.1)
  entailer!

theorem proof_of_kruskal_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_goal.kruskal_low_level_spec_entail_high_level_spec
  intro orig_u orig_v orig_w g u v w n m
  pureIntros
  have henv : KruskalEnv g := by assumption
  let X : Unit → St → Prop := fun _ st => return_is_mst g st.graph_in_state
  have hsafe : safeExec (initStPred g) (KruskalProg g) X := by
    refine ⟨initSt g,rfl,?_⟩
    intro r st hr
    exact Kruskal_correct_concrete g henv _ r st rfl hr
  refine Automation.exp_right_rule (CRules := SacContext.rules) orig_u ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) orig_v ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) orig_w ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) g ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) X ?_
  entailer!
  apply Automation.allp_right_rule
  intro retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros lu lv lw eo lru lrv lrw rg ru rv rw
  pureIntros
  have hr : safeExec (kruskal_state_graph_matches rg) (ret ()) X := by assumption
  obtain ⟨st,hst,ht⟩ := hr
  have hresult : return_is_mst g rg := by
    have hh := ht () st ⟨rfl,rfl⟩
    change return_is_mst g st.graph_in_state at hh
    change st.graph_in_state=rg at hst
    exact hst ▸ hh
  refine Automation.exp_right_rule (CRules := SacContext.rules) lu ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) lv ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) lw ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) eo ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) lru ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) lrv ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) lrw ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) rg ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) ru ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) rv ?_
  refine Automation.exp_right_rule (CRules := SacContext.rules) rw ?_
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_proof_manual
