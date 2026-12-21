import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



set_option maxHeartbeats 350000
set_option maxErrors 1000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem empty_seg (addr ofs:Int):emp |-- naive_C_Rules.IntArray.seg addr ofs ofs []:=by
  exact fun st h=>(naive_C_Rules.IntArray.seg_empty addr ofs ofs).2 st ⟨rfl,h⟩

theorem proof_of_bfs_type_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_1
  left
  intro m edges goods hd nx tlst dist_before n a c dist H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full dist 100005 dist_before)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full dist 100005 (dist_before)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (c <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (m = ((@Zlength (Int × Int)) (edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (AdjBuild n m edges hd nx tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (NxtRange m nx) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (ArcToRange n m tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (1 <= 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (1 <= (n + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) ((dist_before))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : forall (w : Int), (((1 <= w) ∧ (w < 1)) -> (((@Znth Int) (w) ((dist_before)) ((0 : Int))) = (-1))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨dist_before,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp heap hh⟩

theorem proof_of_bfs_type_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_2
  left
  intro m edges goods hd nx tlst n a c dist dl v H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hlen:=Zlength_replace_Znth dl v (-1)
  have hp:∀w,1≤w ∧ w<v+1→Znth w (replace_Znth v (-1) dl) 0=(-1):=by
    intro w hw
    by_cases he:w=v
    · subst w;exact Znth_replace_Znth_Same 0 dl v (-1) (by omega)
    · rw[Znth_replace_Znth_Diff 0 dl v w (-1) (by omega) (by omega) (Ne.symm he)]
      exact H16 w (by omega)
  have hsp:
    (naive_C_Rules.IntArray.full dist 100005 ((@replace_Znth Int) (v) ((-1)) (dl)))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full dist 100005 (replace_Znth v (-1) dl)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (c <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (m = ((@Zlength (Int × Int)) (edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (AdjBuild n m edges hd nx tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (NxtRange m nx) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (ArcToRange n m tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (1 <= (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : ((v + 1) <= (n + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) ((replace_Znth v (-1) dl))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : forall (w : Int), (((1 <= w) ∧ (w < (v + 1))) -> (((@Znth Int) (w) ((replace_Znth v (-1) dl)) ((0 : Int))) = (-1))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨replace_Znth v (-1) dl,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp heap hh⟩

theorem proof_of_bfs_type_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_3
  left
  intro m edges goods hd nx tlst n a c dist dl v H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hp:=init_nil n goods c dl (by intro w hw;exact H16 w (by omega))
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full dist 100005 dl)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) (0 : Int) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) (0 : Int) n)
  ** (naive_C_Rules.IntArray.full dist 100005 (dl)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("queue_")) n)
    cancel
    exact fun st h=>(naive_C_Rules.IntArray.seg_empty (&("queue_")) 0 0).2 st ⟨rfl,h⟩
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (c <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (m = ((@Zlength (Int × Int)) (edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (AdjBuild n m edges hd nx tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (NxtRange m nx) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (ArcToRange n m tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (1 <= 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (1 <= (n + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : ((0 : Int) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : ((0 : Int) = ((@Zlength Int) ((([]:List Int))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : ((0 : Int) <= (1 - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (((@Zlength Int) ((dl))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (BfsInit n goods c (([]:List Int)) (dl) 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨dl,([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

theorem proof_of_bfs_type_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_4_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_4_1
  left
  intro m edges goods hd nx tlst n a c dist dl Q v qh qt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hp:=init_push n goods c Q dl v H21 H1 (by omega) (by omega)
  have hl:=push_length Q v
  have hdl:=Zlength_replace_Znth dl v 0
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ (v :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (naive_C_Rules.IntArray.full dist 100005 ((@replace_Znth Int) (v) ((0 : Int)) (dl)))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q++[v]))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (naive_C_Rules.IntArray.full dist 100005 (replace_Znth v 0 dl)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (c <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (m = ((@Zlength (Int × Int)) (edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (AdjBuild n m edges hd nx tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (NxtRange m nx) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (ArcToRange n m tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (1 <= (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : ((v + 1) <= (n + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (qh = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : ((0 : Int) <= (qt + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : ((qt + 1) = ((@Zlength Int) ((Q++[v])))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : ((qt + 1) <= ((v + 1) - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (((@Zlength Int) ((replace_Znth v 0 dl))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (BfsInit n goods c (Q++[v]) (replace_Znth v 0 dl) (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨replace_Znth v 0 dl,Q++[v],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

theorem proof_of_bfs_type_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_4_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_4_2
  left
  intro m edges goods hd nx tlst n a c dist dl Q v qh qt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hp:=init_skip n goods c Q dl v H21 H1 (by omega)
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 dl)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt (Q))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 (dl)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (c <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (m = ((@Zlength (Int × Int)) (edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (AdjBuild n m edges hd nx tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (NxtRange m nx) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (ArcToRange n m tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (1 <= (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : ((v + 1) <= (n + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (qh = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : ((0 : Int) <= qt) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : (qt = ((@Zlength Int) ((Q)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (qt <= ((v + 1) - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (((@Zlength Int) ((dl))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (BfsInit n goods c (Q) (dl) (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨dl,Q,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

theorem proof_of_bfs_type_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_5
  left
  intro m edges goods hd nx tlst n a c dist dl Q v qh qt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have he:v=n+1:=by omega
  have hinit:BfsInit n goods c Q dl (n+1):=by rw[←he];exact H20
  obtain ⟨hc,hex⟩:=init_core n edges goods c Q dl hinit
  have hex':BfsExpanded n edges Q dl qh:=by rw[H15];exact hex
  have hz:∀j,0≤j ∧ j<Zlength Q→Znth (Znth j Q 0) dl 0=0:=fun j hj=>(hinit.2.2.2.2 j hj).2.2
  have hbound:qh<qt→BfsBounded Q dl (Znth (Znth qh Q 0) dl 0+1):=by
    intro h j hj
    rw[hz qh (by omega),hz j hj]
    omega
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 dl)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt (Q))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 (dl)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (c <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (m = ((@Zlength (Int × Int)) (edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (AdjBuild n m edges hd nx tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (NxtRange m nx) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (ArcToRange n m tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : ((0 : Int) <= qh) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (qh <= qt) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (qt = ((@Zlength Int) ((Q)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (qt <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : (((@Zlength Int) ((dl))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (BfsCore n edges goods c (Q) (dl)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (BfsExpanded n edges (Q) (dl) qh) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : ((qh < qt) -> (BfsBounded (Q) (dl) (((@Znth Int) (((@Znth Int) (qh) ((Q)) ((0 : Int)))) ((dl)) ((0 : Int))) + 1))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨dl,Q,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

theorem proof_of_bfs_type_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_6
  left
  intro m edges goods hd nx tlst n a c dist dl Q qh qt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hnode:=H18.1 qh (by omega)
  have hdist:=H18.2.2.2.2.2.2.1 qh (by omega)
  have hbound:=H20 H1
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 dl)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt (Q))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 (dl)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (c <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (m = ((@Zlength (Int × Int)) (edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (AdjBuild n m edges hd nx tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (NxtRange m nx) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (ArcToRange n m tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (1 <= (qh + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : ((qh + 1) <= qt) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (qt = ((@Zlength Int) ((Q)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (qt <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : ((Znth (qh - (0 : Int)) Q (0 : Int)) = ((@Znth Int) (((qh + 1) - 1)) ((Q)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= (Znth (qh - (0 : Int)) Q (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : ((Znth (qh - (0 : Int)) Q (0 : Int)) <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : ((0 : Int) <= ((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) ((dl)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) ((dl)) ((0 : Int))) <= (n - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (((@Zlength Int) ((dl))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (BfsCore n edges goods c (Q) (dl)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (BfsExpanded n edges (Q) (dl) ((qh + 1) - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (BfsBounded (Q) (dl) (((@Znth Int) ((Znth (qh - (0 : Int)) Q (0 : Int))) ((dl)) ((0 : Int))) + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨dl,Q,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hsp heap hh⟩

theorem proof_of_bfs_type_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_7
  left
  intro m edges goods hd nx tlst n a c dist dl Q qh qt u H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hhead:=H9.2.2.2.2.2.1 u (by omega)
  have hscan:=scan_entry n m edges hd nx tlst Q dl u H9 (by omega)
  have harc:(Znth (u-1) hd 0≠-1)→1≤Znth (Znth (u-1) hd 0) tlst 0 ∧ Znth (Znth (u-1) hd 0) tlst 0≤n:=by
    intro hn;exact H11 _ (by omega)
  have hroom:(Znth (u-1) hd 0≠-1 ∧ Znth (Znth (Znth (u-1) hd 0) tlst 0) dl 0<0)→qt<n:=by
    intro h;have hr:=queue_room_core n edges goods c Q dl H22 _ (harc h.1) h.2;omega
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 dl)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt (Q))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 (dl)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (c <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (m = ((@Zlength (Int × Int)) (edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (AdjBuild n m edges hd nx tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (NxtRange m nx) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (ArcToRange n m tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (1 <= qh) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (qh <= qt) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (qt = ((@Zlength Int) ((Q)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (qt <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : (u = ((@Znth Int) ((qh - 1)) ((Q)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= u) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (u <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : ((0 : Int) <= ((@Znth Int) (u) ((dl)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Znth Int) (u) ((dl)) ((0 : Int))) <= (n - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : ((-1) <= (Znth (u - 1) hd (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : ((Znth (u - 1) hd (0 : Int)) < (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (((@Zlength Int) ((dl))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (((Znth (u - 1) hd (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int))) <= n))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : ((((Znth (u - 1) hd (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth (u - 1) hd (0 : Int))) (tlst) ((0 : Int)))) ((dl)) ((0 : Int))) < (0 : Int))) -> (qt < n)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : (BfsCore n edges goods c (Q) (dl)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (BfsExpanded n edges (Q) (dl) (qh - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp27 : (BfsBounded (Q) (dl) (((@Znth Int) (u) ((dl)) ((0 : Int))) + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp28 : (BfsScan m edges nx tlst (Q) (dl) u (Znth (u - 1) hd (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨dl,Q,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hsp heap hh⟩

theorem proof_of_bfs_type_entail_wit_8_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_8_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_8_1
  left
  intro m edges goods hd nx tlst n a c dist dl Q qh qt u e H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hw:=H26 H2
  have hn:=H12 e (by omega)
  have hu:u∈Q:=by rw[H18];exact nth_mem Q 0 (qh-1) (by omega)
  have hidx:=H28.2.2.2.2.2.2.1 (qh-1) (by omega)
  have hreal:MReach n edges goods c u (Znth u dl 0):=by
    rw[H18];exact H28.2.2.2.2.1 (qh-1) (by omega)
  rw[←H18] at hidx
  have hne:Znth e tlst 0≠u:=by intro he;rw[he] at H1;omega
  have hwrite:=Znth_replace_Znth_Same 0 dl (Znth e tlst 0) (Znth u dl 0+1) (by omega)
  have hframe:=write_frame n edges goods c Q dl H28 (Znth e tlst 0) (Znth u dl 0+1) hw H1 (by omega)
  have huframe:=hframe u hu
  have hmr:=reach_step n edges goods c u (Znth e tlst 0) (Znth u dl 0) (by omega) hw
    (scan_current n m edges hd nx tlst Q dl u e H11 H10.symm H2 H31) hreal
  have hc:=core_push n edges goods c Q dl u (Znth e tlst 0) (by omega) H28 H30 hu hw H1 (by omega) hmr
  have he:=expanded_push n edges goods c Q dl u (Znth e tlst 0) (qh-1) (by omega) H28 hw H1 (by omega) H29
  have hb:=bounded_push n edges goods c Q dl u (Znth e tlst 0) (by omega) H28 H30 hw H1
  have hs:=scan_step m edges nx tlst Q dl (Q++[Znth e tlst 0]) (replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl) u e H2 H31
    (fun w hw=>List.mem_append_left _ hw) hframe huframe (List.mem_append_right _ (List.mem_singleton_self _)) (by rw[hwrite,huframe])
  have hlength:=push_length Q (Znth e tlst 0)
  have hdlength:=Zlength_replace_Znth dl (Znth e tlst 0) (Znth u dl 0+1)
  have hqread:=push_old Q (Znth e tlst 0) 0 (qh-1) (by omega)
  have hroom0:=H27 ⟨H2,H1⟩
  have harc:Znth e nx 0≠-1→1≤Znth (Znth e nx 0) tlst 0 ∧ Znth (Znth e nx 0) tlst 0≤n:=by
    intro h;exact H13 _ (by omega)
  have hroom:(Znth e nx 0≠-1 ∧ Znth (Znth (Znth e nx 0) tlst 0) (replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl) 0<0)→qt+1<n:=by
    intro h;have hr:=queue_room_core n edges goods c (Q++[Znth e tlst 0]) (replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl) hc _ (harc h.1) h.2;omega
  have hbfinal:BfsBounded (Q++[Znth e tlst 0]) (replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl) (Znth u (replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl) 0+1):=by rw[huframe];exact hb
  have hsp:
    (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q ++ ((Znth e tlst (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (naive_C_Rules.IntArray.full dist 100005 ((@replace_Znth Int) ((Znth e tlst (0 : Int))) (((Znth u dl (0 : Int)) + 1)) (dl)))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) (qt + 1) (Q++[Znth e tlst 0]))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) (qt + 1) n)
  ** (naive_C_Rules.IntArray.full dist 100005 (replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (c <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (m = ((@Zlength (Int × Int)) (edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (AdjBuild n m edges hd nx tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (NxtRange m nx) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (ArcToRange n m tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (1 <= qh) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (qh <= (qt + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : ((qt + 1) = ((@Zlength Int) ((Q++[Znth e tlst 0])))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : ((qt + 1) <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : (u = ((@Znth Int) ((qh - 1)) ((Q++[Znth e tlst 0])) ((0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= u) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (u <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : ((0 : Int) <= ((@Znth Int) (u) ((replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Znth Int) (u) ((replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl)) ((0 : Int))) <= (n - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : ((-1) <= (Znth e nx (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : ((Znth e nx (0 : Int)) < (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (((@Zlength Int) ((replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (((Znth e nx (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int))) <= n))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : ((((Znth e nx (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) ((replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl)) ((0 : Int))) < (0 : Int))) -> ((qt + 1) < n)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : (BfsCore n edges goods c (Q++[Znth e tlst 0]) (replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (BfsExpanded n edges (Q++[Znth e tlst 0]) (replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl) (qh - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp27 : (BfsBounded (Q++[Znth e tlst 0]) (replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl) (((@Znth Int) (u) ((replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl)) ((0 : Int))) + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp28 : (BfsScan m edges nx tlst (Q++[Znth e tlst 0]) (replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl) u (Znth e nx (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨replace_Znth (Znth e tlst 0) (Znth u dl 0+1) dl,Q++[Znth e tlst 0],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hsp heap hh⟩

theorem proof_of_bfs_type_entail_wit_8_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_8_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_8_2
  left
  intro m edges goods hd nx tlst n a c dist dl Q qh qt u e H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hw:=H26 H2
  have hn:=H12 e (by omega)
  have hu:u∈Q:=by rw[H18];exact nth_mem Q 0 (qh-1) (by omega)
  have hidx:=H28.2.2.2.2.2.2.1 (qh-1) (by omega)
  have hreal:MReach n edges goods c u (Znth u dl 0):=by
    rw[H18];exact H28.2.2.2.2.1 (qh-1) (by omega)
  rw[←H18] at hidx
  have hin:Znth e tlst 0∈Q:=(H28.2.2.1 _ hw).mpr H1
  obtain ⟨j,hj,hjl,hir⟩:=mem_nth Q 0 _ hin
  have hb0:=H30 j ⟨hj,hjl⟩
  rw[hir] at hb0
  have hs:=scan_step m edges nx tlst Q dl Q dl u e H2 H31 (fun _ h=>h) (fun _ _=>rfl) rfl hin hb0
  have harc:Znth e nx 0≠-1→1≤Znth (Znth e nx 0) tlst 0 ∧ Znth (Znth e nx 0) tlst 0≤n:=by
    intro h;exact H13 _ (by omega)
  have hroom:(Znth e nx 0≠-1 ∧ Znth (Znth (Znth e nx 0) tlst 0) (dl) 0<0)→qt<n:=by
    intro h;have hr:=queue_room_core n edges goods c (Q) (dl) H28 _ (harc h.1) h.2;omega
  have hsp:
    (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full dist 100005 dl)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt (Q))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 (dl)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (c <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (m = ((@Zlength (Int × Int)) (edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (AdjBuild n m edges hd nx tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (NxtRange m nx) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (ArcToRange n m tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (1 <= qh) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (qh <= qt) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (qt = ((@Zlength Int) ((Q)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (qt <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : (u = ((@Znth Int) ((qh - 1)) ((Q)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= u) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (u <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : ((0 : Int) <= ((@Znth Int) (u) ((dl)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Znth Int) (u) ((dl)) ((0 : Int))) <= (n - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : ((-1) <= (Znth e nx (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : ((Znth e nx (0 : Int)) < (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (((@Zlength Int) ((dl))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (((Znth e nx (0 : Int)) ≠ (-1)) -> ((1 <= ((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) ∧ (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int))) <= n))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : ((((Znth e nx (0 : Int)) ≠ (-1)) ∧ (((@Znth Int) (((@Znth Int) ((Znth e nx (0 : Int))) (tlst) ((0 : Int)))) ((dl)) ((0 : Int))) < (0 : Int))) -> (qt < n)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : (BfsCore n edges goods c (Q) (dl)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (BfsExpanded n edges (Q) (dl) (qh - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp27 : (BfsBounded (Q) (dl) (((@Znth Int) (u) ((dl)) ((0 : Int))) + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp28 : (BfsScan m edges nx tlst (Q) (dl) u (Znth e nx (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨dl,Q,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hsp heap hh⟩

theorem proof_of_bfs_type_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_entail_wit_9
  left
  intro m edges goods hd nx tlst n a c dist dl Q qh qt u e H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hs:BfsScan m edges nx tlst Q dl u (-1):=by rw[←H1];exact H30
  have he:=scan_expand n m edges hd nx tlst Q dl qh u H9.symm H10 (by omega) H17 (by omega) H28 hs
  have hb:qh<qt→BfsBounded Q dl (Znth (Znth qh Q 0) dl 0+1):=by
    intro h j hj
    have hmono:=H27.2.2.2.2.2.1 (qh-1) qh (by omega) (by omega) (by omega)
    rw[←H17] at hmono
    have hbound:=H29 j hj
    omega
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 dl)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt (Q))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 (dl)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (c <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (m = ((@Zlength (Int × Int)) (edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (AdjBuild n m edges hd nx tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (NxtRange m nx) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (ArcToRange n m tlst) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : ((0 : Int) <= qh) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (qh <= qt) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (qt = ((@Zlength Int) ((Q)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (qt <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : (((@Zlength Int) ((dl))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (BfsCore n edges goods c (Q) (dl)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (BfsExpanded n edges (Q) (dl) qh) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : ((qh < qt) -> (BfsBounded (Q) (dl) (((@Znth Int) (((@Znth Int) (qh) ((Q)) ((0 : Int)))) ((dl)) ((0 : Int))) + 1))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨dl,Q,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

theorem proof_of_bfs_type_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.bfs_type_return_wit_1
  left
  intro m edges goods hd nx tlst n a c dist dl Q qh qt H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have he:qh=Zlength Q:=by omega
  have hp:=bfs_result n edges goods c Q dl (by omega) H18 (by rw[←he];exact H19)
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.seg ( &( "queue_" ) ) (0 : Int) qt Q)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "queue_" ) ) qt n)
  ** (naive_C_Rules.IntArray.full dist 100005 dl)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full dist 100005 (dl)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    sep_apply (naive_C_Rules.IntArray.seg_to_undef_seg (&("queue_")) 0 qt Q)
    sep_apply (naive_C_Rules.IntArray.undef_seg_merge_to_undef_full (&("queue_")) 0 qt n (by omega))
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (((@Zlength Int) ((dl))) = 100005) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (BfsRowResult n edges goods c (dl)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨dl,hp0,hp1,hsp heap hh⟩

theorem proof_of_solver_safety_wit_34 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_safety_wit_34 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_safety_wit_34
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows out l1 v i tp0 sum __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36
  intro heap hh
  have hb:=prefix_sum_bounds l1 i 99999 (by omega) (by
    intro j hj;have hh:=H35 j (by omega);omega)
  have hv:=H35 i (by omega)
  have hp0 : ((sum + (Znth i l1 (0 : Int))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : ((-9223372036854775808) <= (sum + (Znth i l1 (0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hp0,hp1⟩

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_1
  left
  intro tree_edges goods edge_u edge_v dist_before n m k s a eu ev cost __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hedges:=H11
  rw[←H13] at hedges
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "head_" ) ) 1 (n + 1))
  ** (naive_C_Rules.IntArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 1 (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "head_" ) ) 1 (n + 1))
  ** (naive_C_Rules.IntArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    exact fun st h=>(naive_C_Rules.IntArray.seg_empty (&("head_")) 1 1).2 st ⟨rfl,h⟩
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (1 <= (n + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((([]:List Int)))) = (1 - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (1 - 1))) -> ((Znth j (([]:List Int)) (0 : Int)) = (-1))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (((@Zlength (List Int)) (dist_before)) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp heap hh⟩

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_2
  left
  intro tree_edges goods edge_u edge_v dist_before n m k s a eu ev cost hd0 v __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hlen:=push_length hd0 (-1)
  have hp:∀j,0≤j ∧ j<v→Znth j (hd0++[(-1)]) 0=(-1):=by
    intro j hj
    by_cases he:j<v-1
    · rw[push_old hd0 (-1) 0 j (by omega)];exact H21 j ⟨hj.1,he⟩
    · rw[show j=Zlength hd0 by omega,push_last]
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (v + 1) (hd0 ++ ((-1) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "head_" ) ) (v + 1) (n + 1))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (v + 1) (hd0++[(-1)]))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "head_" ) ) (v + 1) (n + 1))
  ** (naive_C_Rules.IntArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : ((v + 1) <= (n + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((hd0++[(-1)]))) = ((v + 1) - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((v + 1) - 1))) -> ((Znth j (hd0++[(-1)]) (0 : Int)) = (-1))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (((@Zlength (List Int)) (dist_before)) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd0++[(-1)],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp heap hh⟩

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_3
  left
  intro tree_edges goods edge_u edge_v dist_before n m k s a eu ev cost hd0 v __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have he:v=n+1:=by omega
  have ha:=adjacency_init n tree_edges hd0 (by omega) (by intro u hu;exact H21 (u-1) (by omega))
  have hn:NxtRange 0 []:=by intro j hj;omega
  have ht:ArcToRange n 0 []:=by intro j hj;omega
  have hedge:(0:Int)<m→((1≤Znth 0 edge_u 0 ∧ Znth 0 edge_u 0≤n) ∧ 1≤Znth 0 edge_v 0) ∧ Znth 0 edge_v 0≤n:=by
    intro h
    have hp:=H12 0 (by omega)
    have hr:=H17 0 (by omega)
    omega
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 v hd0)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "head_" ) ) v (n + 1))
  ** (naive_C_Rules.IntArray.undef_full ( &( "nxt_" ) ) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "to_" ) ) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd0))
  ** (naive_C_Rules.IntArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * (0 : Int)) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "nxt_" ) ) (2 * (0 : Int)) (2 * m))
  ** (naive_C_Rules.IntArray.seg ( &( "to_" ) ) (0 : Int) (2 * (0 : Int)) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "to_" ) ) (2 * (0 : Int)) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    rw[he]
    sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("nxt_")) (2*m))
    sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("to_")) (2*m))
    sep_apply (naive_C_Rules.IntArray.undef_seg_empty (&("head_")) (n+1)).1
    cancel
    sep_apply_right (empty_seg (&("nxt_")) 0)
    sep_apply_right (empty_seg (&("to_")) 0)
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((0 : Int) < m) -> ((((1 <= (Znth (0 : Int) edge_u (0 : Int))) ∧ ((Znth (0 : Int) edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth (0 : Int) edge_v (0 : Int)))) ∧ ((Znth (0 : Int) edge_v (0 : Int)) <= n))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Zlength Int) ((hd0))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (((@Zlength Int) ((([]:List Int)))) = (2 * (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (((@Zlength Int) ((([]:List Int)))) = (2 * (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (AdjBuild n (0 : Int) tree_edges (hd0) (([]:List Int)) (([]:List Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (NxtRange (0 : Int) (([]:List Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (ArcToRange n (0 : Int) (([]:List Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : (((@Zlength (List Int)) (dist_before)) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd0,([]:List Int),([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hsp heap hh⟩

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_4
  left
  intro tree_edges goods edge_u edge_v dist_before n m k s a eu ev cost hd nx tlst i __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hedge:=H12 i (by omega)
  have hr:=H17 i (by omega)
  have huf:1≤Znth i edge_u 0 ∧ Znth i edge_u 0≤n:=by omega
  have hwf:1≤Znth i edge_v 0 ∧ Znth i edge_v 0≤n:=by omega
  have hne:Znth i edge_u 0≠Znth i edge_v 0:=by omega
  have hframe:Znth (Znth i edge_v 0-1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd) 0=Znth (Znth i edge_v 0-1) hd 0:=
    Znth_replace_Znth_Diff 0 hd (Znth i edge_u 0-1) (Znth i edge_v 0-1) (2*i) (by omega) (by omega) (by omega)
  have hlen1:=Zlength_replace_Znth hd (Znth i edge_u 0-1) (2*i)
  have hlen2:=Zlength_replace_Znth (replace_Znth (Znth i edge_u 0-1) (2*i) hd) (Znth i edge_v 0-1) (2*i+1)
  have hdefault:Znth i tree_edges (0,0)=Znth i tree_edges __default:=Znth_indep tree_edges i (0,0) __default (by omega)
  have ha:=adjacency_insert n i tree_edges hd nx tlst (replace_Znth (Znth i edge_v 0-1) (2*i+1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd)) (Znth i edge_u 0) (Znth i edge_v 0)
    (Znth (Znth i edge_u 0-1) hd 0) (Znth (Znth i edge_v 0-1) hd 0) (by omega) H24 huf hwf hne
    (by rw[hdefault];exact hr.1.symm) (by rw[hdefault];exact hr.2.symm) (by omega)
    (by rw[Znth_replace_Znth_Diff 0 (replace_Znth (Znth i edge_u 0-1) (2*i) hd) (Znth i edge_v 0-1) (Znth i edge_u 0-1) (2*i+1) (by omega) (by omega) (by omega)];exact Znth_replace_Znth_Same 0 hd _ _ (by omega))
    (Znth_replace_Znth_Same 0 (replace_Znth (Znth i edge_u 0-1) (2*i) hd) _ _ (by omega))
    (by intro x hx hxu hxw;rw[Znth_replace_Znth_Diff 0 (replace_Znth (Znth i edge_u 0-1) (2*i) hd) (Znth i edge_v 0-1) (x-1) (2*i+1) (by omega) (by omega) (by omega),Znth_replace_Znth_Diff 0 hd (Znth i edge_u 0-1) (x-1) (2*i) (by omega) (by omega) (by omega)]) rfl rfl
  rw[←hframe] at ha
  have hn:=adj_nxt_range n (i+1) tree_edges (replace_Znth (Znth i edge_v 0-1) (2*i+1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd)) ((nx++[Znth (Znth i edge_u 0-1) hd 0])++[Znth (Znth i edge_v 0-1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd) 0]) ((tlst++[Znth i edge_v 0])++[Znth i edge_u 0]) ha (by omega)
  have hnr:=ha.2.1
  have htr:=ha.2.2.1
  have hb:=push2_bounds tlst (Znth i edge_v 0) (Znth i edge_u 0) 1 n (by intro j hj;exact H26 j (by omega)) hwf huf
  have ht:ArcToRange n (i+1) ((tlst++[Znth i edge_v 0])++[Znth i edge_u 0]):=by intro j hj;exact hb j (by omega)
  have hnext:i+1<m→((1≤Znth (i+1) edge_u 0 ∧ Znth (i+1) edge_u 0≤n) ∧ 1≤Znth (i+1) edge_v 0) ∧ Znth (i+1) edge_v 0≤n:=by
    intro h
    have hb:=H12 (i+1) (by omega)
    have he:=H17 (i+1) (by omega)
    omega
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i edge_v (0 : Int)) - 1)) (((2 * i) + 1)) (((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)))))
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.IntArray.seg ( &( "nxt_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((nx ++ ((Znth ((Znth i edge_u (0 : Int)) - 1) hd (0 : Int)) :: (@List.nil Int))) ++ ((Znth ((Znth i edge_v (0 : Int)) - 1) ((@replace_Znth Int) (((Znth i edge_u (0 : Int)) - 1)) ((2 * i)) (hd)) (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "nxt_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (naive_C_Rules.IntArray.seg ( &( "to_" ) ) (0 : Int) (((2 * i) + 1) + 1) ((tlst ++ ((Znth i edge_v (0 : Int)) :: (@List.nil Int))) ++ ((Znth i edge_u (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "to_" ) ) (((2 * i) + 1) + 1) (2 * m))
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (replace_Znth (Znth i edge_v 0-1) (2*i+1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd)))
  ** (naive_C_Rules.IntArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * (i + 1)) ((nx++[Znth (Znth i edge_u 0-1) hd 0])++[Znth (Znth i edge_v 0-1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd) 0]))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "nxt_" ) ) (2 * (i + 1)) (2 * m))
  ** (naive_C_Rules.IntArray.seg ( &( "to_" ) ) (0 : Int) (2 * (i + 1)) ((tlst++[Znth i edge_v 0])++[Znth i edge_u 0]))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "to_" ) ) (2 * (i + 1)) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    have hend:2*i+1+1=2*(i+1):=by omega
    rw[hend]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : ((i + 1) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((i + 1) < m) -> ((((1 <= (Znth (i + 1) edge_u (0 : Int))) ∧ ((Znth (i + 1) edge_u (0 : Int)) <= n)) ∧ (1 <= (Znth (i + 1) edge_v (0 : Int)))) ∧ ((Znth (i + 1) edge_v (0 : Int)) <= n))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Zlength Int) ((replace_Znth (Znth i edge_v 0-1) (2*i+1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd)))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (((@Zlength Int) (((nx++[Znth (Znth i edge_u 0-1) hd 0])++[Znth (Znth i edge_v 0-1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd) 0]))) = (2 * (i + 1))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (((@Zlength Int) (((tlst++[Znth i edge_v 0])++[Znth i edge_u 0]))) = (2 * (i + 1))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (AdjBuild n (i + 1) tree_edges (replace_Znth (Znth i edge_v 0-1) (2*i+1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd)) ((nx++[Znth (Znth i edge_u 0-1) hd 0])++[Znth (Znth i edge_v 0-1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd) 0]) ((tlst++[Znth i edge_v 0])++[Znth i edge_u 0])) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (NxtRange (i + 1) ((nx++[Znth (Znth i edge_u 0-1) hd 0])++[Znth (Znth i edge_v 0-1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd) 0])) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (ArcToRange n (i + 1) ((tlst++[Znth i edge_v 0])++[Znth i edge_u 0])) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : (((@Zlength (List Int)) (dist_before)) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc dist_before __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨replace_Znth (Znth i edge_v 0-1) (2*i+1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd),(nx++[Znth (Znth i edge_u 0-1) hd 0])++[Znth (Znth i edge_v 0-1) (replace_Znth (Znth i edge_u 0-1) (2*i) hd) 0],(tlst++[Znth i edge_v 0])++[Znth i edge_u 0],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hsp heap hh⟩

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_5
  left
  intro tree_edges goods edge_u edge_v dist_before n m k s a eu ev cost hd nx tlst i __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have he:i=m:=by omega
  have ha:AdjBuild n m tree_edges hd nx tlst:=by rw[←he];exact H24
  have hn:NxtRange m nx:=by rw[←he];exact H25
  have ht:ArcToRange n m tlst:=by rw[←he];exact H26
  have hr:BfsRows n tree_edges goods dist_before 1:=by intro c v hc;omega
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.seg ( &( "nxt_" ) ) (0 : Int) (2 * i) nx)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "nxt_" ) ) (2 * i) (2 * m))
  ** (naive_C_Rules.IntArray.seg ( &( "to_" ) ) (0 : Int) (2 * i) tlst)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "to_" ) ) (2 * i) (2 * m))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 dist_before)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 (dist_before)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    rw[he]
    sep_apply (naive_C_Rules.IntArray.seg_to_full (&("nxt_")) 0 (2*m) nx)
    sep_apply (naive_C_Rules.IntArray.seg_to_full (&("to_")) 0 (2*m) tlst)
    sep_apply (naive_C_Rules.IntArray.undef_seg_empty (&("nxt_")) (2*m)).1
    sep_apply (naive_C_Rules.IntArray.undef_seg_empty (&("to_")) (2*m)).1
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (1 <= (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((hd))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Zlength Int) ((nx))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (((@Zlength Int) ((tlst))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (AdjBuild n m tree_edges (hd) (nx) (tlst)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (NxtRange m (nx)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (ArcToRange n m (tlst)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (((@Zlength (List Int)) ((dist_before))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc (dist_before) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (BfsRows n tree_edges goods (dist_before) 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd,nx,tlst,dist_before,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hsp heap hh⟩

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_6
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows c __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hdefault:Znth c rows []=Znth c rows __default_2:=Znth_indep rows c [] __default_2 (by omega)
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 rows)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 (rows))
  ** (naive_C_Rules.IntArray.full ((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + ((0 : Int) * sizeof(INT))) 100005 (Znth c (rows) __default_2)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    simp only[Int.zero_mul,Int.add_zero]
    rw[←hdefault]
    have haddr:c*(sizeof(INT)*cap)=c*cap*sizeof(INT):=by ring
    rw[haddr]
    have hsplit : naive_C_Rules.IntArray2.full (&("dist_")) rowCount cap rows |-- naive_C_Rules.IntArray.full ((&("dist_"))+c*cap*sizeof(INT)) cap (Znth c rows []) ** naive_C_Rules.IntArray2.missing_i (&("dist_")) c 0 rowCount cap rows := naive_C_Rules.IntArray2.full_split_to_missing_i (&("dist_")) c rowCount cap rows (by omega)
    sep_apply hsplit
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (c <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((hd))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Zlength Int) ((nx))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (((@Zlength Int) ((tlst))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (AdjBuild n m tree_edges (hd) (nx) (tlst)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (NxtRange m (nx)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (ArcToRange n m (tlst)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (((@Zlength (List Int)) ((rows))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc (rows) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (BfsRows n tree_edges goods (rows) c) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd,nx,tlst,rows,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hsp heap hh⟩

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_7
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows c dist_after __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hl:=Zlength_replace_Znth rows c dist_after
  have hr:=rows_step n k s c tree_edges goods rows dist_after (by omega) (by omega) H14 H3 H29 H2
  have hrl:∀cc,0≤cc ∧ cc<105→Zlength (Znth cc (replace_Znth c dist_after rows) __default_2)=100005:=by
    intro cc hcc
    by_cases he:cc=c
    · subst cc;rw[Znth_replace_Znth_Same __default_2 rows c dist_after (by omega)];exact H1
    · rw[Znth_replace_Znth_Diff __default_2 rows c cc dist_after (by omega) (by omega) (Ne.symm he)]
      exact H28 cc hcc
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full ((( &( "dist_" ) ) + (c * (sizeof(INT) * 100005))) + ((0 : Int) * sizeof(INT))) 100005 dist_after)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.missing_i ( &( "dist_" ) ) c (0 : Int) 105 100005 rows)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 (replace_Znth c dist_after rows)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    simp only[Int.zero_mul,Int.add_zero]
    have haddr:c*(sizeof(INT)*cap)=c*cap*sizeof(INT):=by ring
    rw[haddr]
    have hmerge : naive_C_Rules.IntArray.full ((&("dist_"))+c*cap*sizeof(INT)) cap dist_after ** naive_C_Rules.IntArray2.missing_i (&("dist_")) c 0 rowCount cap rows |-- naive_C_Rules.IntArray2.full (&("dist_")) rowCount cap (replace_Znth c dist_after rows) := naive_C_Rules.IntArray2.missing_i_merge_to_full (&("dist_")) c rowCount cap rows dist_after (by omega)
    sep_apply hmerge
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= (c + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : ((c + 1) <= (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((hd))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Zlength Int) ((nx))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (((@Zlength Int) ((tlst))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (AdjBuild n m tree_edges (hd) (nx) (tlst)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (NxtRange m (nx)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (ArcToRange n m (tlst)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (((@Zlength (List Int)) ((replace_Znth c dist_after rows))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc (replace_Znth c dist_after rows) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (BfsRows n tree_edges goods (replace_Znth c dist_after rows) (c + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd,nx,tlst,replace_Znth c dist_after rows,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hsp heap hh⟩

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_8
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows c __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have he:c=k+1:=by omega
  have hr:BfsRows n tree_edges goods rows (k+1):=by rw[←he];exact H28
  have ho:OutPrefix n s tree_edges goods [] 0:=by intro i hi;omega
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 rows)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 1 (([]:List Int)))
  ** (naive_C_Rules.Int64Array.undef_seg cost 1 (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 (rows)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    exact fun st h=>(naive_C_Rules.Int64Array.seg_empty cost 1 1).2 st ⟨rfl,h⟩
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 = 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (((@Zlength Int) ((([]:List Int)))) = (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((hd))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Zlength Int) ((nx))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (((@Zlength Int) ((tlst))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (((@Zlength (List Int)) ((rows))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc (rows) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (BfsRows n tree_edges goods (rows) (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (OutPrefix n s tree_edges goods (([]:List Int)) (1 - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd,nx,tlst,rows,([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hsp heap hh⟩

theorem proof_of_solver_entail_wit_9_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_9_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_9_1
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows out v __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have ht:TmpPrefix n tree_edges goods v [] 0:=by intro j hj;omega
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v out)
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.undef_full ( &( "tmp_" ) ) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 rows)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v (out))
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.seg ( &( "tmp_" ) ) (0 : Int) (1 - 1) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tmp_" ) ) (1 - 1) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 (rows)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("tmp_")) k)
    sep_apply_right (empty_seg (&("tmp_")) 0)
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= v) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (v <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((out))) = (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (1 <= 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (1 <= (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (((@Zlength Int) ((hd))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (((@Zlength Int) ((nx))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (((@Zlength Int) ((tlst))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (((@Zlength (List Int)) ((rows))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc (rows) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (BfsRows n tree_edges goods (rows) (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp27 : (OutPrefix n s tree_edges goods (out) (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp28 : (((@Zlength Int) ((([]:List Int)))) = (1 - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp29 : (TmpPrefix n tree_edges goods v (([]:List Int)) (1 - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd,nx,tlst,rows,out,([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hsp heap hh⟩

theorem proof_of_solver_entail_wit_9_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_9_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_9_2
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows out tmpl v __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have ht:TmpPrefix n tree_edges goods v [] 0:=by intro j hj;omega
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v out)
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full ( &( "tmp_" ) ) k tmpl)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 rows)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v (out))
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.seg ( &( "tmp_" ) ) (0 : Int) (1 - 1) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tmp_" ) ) (1 - 1) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 (rows)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    sep_apply (naive_C_Rules.IntArray.full_to_undef_full (&("tmp_")) k tmpl)
    sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("tmp_")) k)
    sep_apply_right (empty_seg (&("tmp_")) 0)
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= v) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (v <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((out))) = (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (1 <= 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (1 <= (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (((@Zlength Int) ((hd))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (((@Zlength Int) ((nx))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (((@Zlength Int) ((tlst))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (((@Zlength (List Int)) ((rows))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc (rows) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (BfsRows n tree_edges goods (rows) (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp27 : (OutPrefix n s tree_edges goods (out) (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp28 : (((@Zlength Int) ((([]:List Int)))) = (1 - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp29 : (TmpPrefix n tree_edges goods v (([]:List Int)) (1 - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd,nx,tlst,rows,out,([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hsp heap hh⟩

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_10
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows out tp v c __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hdefault:Znth c rows []=Znth c rows __default_2:=Znth_indep rows c [] __default_2 (by omega)
  have ht:=tmp_push n k c v tree_edges goods tp rows (by omega) (by omega) H30 H31 H28
  rw[hdefault] at ht
  have hl:=push_length tp (Znth v (Znth c rows __default_2) 0)
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "tmp_" ) ) (0 : Int) ((c - 1) + 1) (tp ++ (((@Znth Int) (v) ((Znth c rows __default_2)) ((0 : Int))) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tmp_" ) ) ((c - 1) + 1) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 rows)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v out)
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v (out))
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.seg ( &( "tmp_" ) ) (0 : Int) ((c + 1) - 1) (tp++[Znth v (Znth c rows __default_2) 0]))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tmp_" ) ) ((c + 1) - 1) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 (rows)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    have hend:(c-1)+1=(c+1)-1:=by omega
    rw[hend]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= v) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (v <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((out))) = (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (1 <= (c + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : ((c + 1) <= (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (((@Zlength Int) ((hd))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (((@Zlength Int) ((nx))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (((@Zlength Int) ((tlst))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (((@Zlength (List Int)) ((rows))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc (rows) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (BfsRows n tree_edges goods (rows) (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp27 : (OutPrefix n s tree_edges goods (out) (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp28 : (((@Zlength Int) ((tp++[Znth v (Znth c rows __default_2) 0]))) = ((c + 1) - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp29 : (TmpPrefix n tree_edges goods v (tp++[Znth v (Znth c rows __default_2) 0]) ((c + 1) - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd,nx,tlst,rows,out,tp++[Znth v (Znth c rows __default_2) 0],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hsp heap hh⟩

theorem proof_of_solver_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_11 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_11
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows out tp v c __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have he:c-1=k:=by omega
  have ht:TmpPrefix n tree_edges goods v tp k:=by rw[←he];exact H31
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v out)
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.seg ( &( "tmp_" ) ) (0 : Int) (c - 1) tp)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "tmp_" ) ) (c - 1) k)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 rows)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v (out))
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k (tp))
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 (rows)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    rw[he]
    sep_apply (naive_C_Rules.IntArray.seg_to_full (&("tmp_")) 0 k tp)
    sep_apply (naive_C_Rules.IntArray.undef_seg_empty (&("tmp_")) k).1
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= v) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (v <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((out))) = (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Zlength Int) ((hd))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (((@Zlength Int) ((nx))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (((@Zlength Int) ((tlst))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (((@Zlength (List Int)) ((rows))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc (rows) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (BfsRows n tree_edges goods (rows) (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : (OutPrefix n s tree_edges goods (out) (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (TmpPrefix n tree_edges goods v (tp) k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd,nx,tlst,rows,out,tp,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hsp heap hh⟩

theorem proof_of_solver_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_12 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_12
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows out l v l1 __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hl:Zlength l1=k:=by
    have hget:
      (naive_C_Rules.IntArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k l1)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v out)
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 rows)
      |-- “ Zlength l1=k ”:=by
      generalize hCap:(100005:Int)=cap
      generalize hRows:(105:Int)=rowCount
      prop_apply (naive_C_Rules.IntArray.full_Zlength ((&("tmp_"))+0*sizeof(INT)) k l1)
      Intros_p hlen
      exact fun _ _=>hlen
    exact hget heap hh
  have hlold:Zlength l=k:=by change (l.length:Int)=k;rw[H1.length_eq];exact hl
  have hb:=perm_bounds l l1 0 (n-1) H1 (by intro j hj;exact (H29 j (by omega)).1)
  have hbfinal:∀j,0≤j ∧ j<k→0≤Znth j l1 0 ∧ Znth j l1 0≤n-1:=by intro j hj;exact hb j (by omega)
  have hsp:
    (naive_C_Rules.IntArray.full (( &( "tmp_" ) ) + ((0 : Int) * sizeof(INT))) k l1)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v out)
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 rows)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v (out))
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full ( &( "tmp_" ) ) k (l1))
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 (rows)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    simp only[Int.zero_mul,Int.add_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i goods (0 : Int))) ∧ ((Znth i goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((Znth i edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i tree_edges __default)))) ∧ ((Znth i edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= v) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (v <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((out))) = (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : ((0 : Int) <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (((@Zlength Int) ((hd))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (((@Zlength Int) ((nx))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (((@Zlength Int) ((tlst))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (((@Zlength (List Int)) ((rows))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc (rows) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (BfsRows n tree_edges goods (rows) (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp27 : (OutPrefix n s tree_edges goods (out) (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp28 : (((@Zlength Int) ((l1))) = k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp29 : (mono_nondec (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp30 : (((@Zlength Int) ((l))) = k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp31 : (TmpPrefix n tree_edges goods v (l) k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp32 : (Permutation (l) (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j (l1) (0 : Int))) ∧ ((Znth j (l1) (0 : Int)) <= (n - 1)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp34 : ((0 : Int) = (ZSum (((@sublist Int) ((0 : Int)) ((0 : Int)) ((l1)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd,nx,tlst,rows,out,l1,l,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hp31,hp32,hp33,hp34,hsp heap hh⟩

theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_13 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_13
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows out l1 v i tp0 sum __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hsum:=prefix_sum_step l1 i (by omega)
  have hsp:
    (naive_C_Rules.IntArray.full ( &( "tmp_" ) ) k l1)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v out)
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 rows)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v (out))
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full ( &( "tmp_" ) ) k (l1))
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 (rows)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (1 <= v) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (v <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((out))) = (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : ((i + 1) <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (((@Zlength Int) ((hd))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (((@Zlength Int) ((nx))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : (((@Zlength Int) ((tlst))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (((@Zlength (List Int)) ((rows))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc (rows) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (BfsRows n tree_edges goods (rows) (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp27 : (OutPrefix n s tree_edges goods (out) (v - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp28 : (((@Zlength Int) ((l1))) = k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp29 : (mono_nondec (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp30 : (((@Zlength Int) ((tp0))) = k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp31 : (TmpPrefix n tree_edges goods v (tp0) k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp32 : (Permutation (tp0) (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp33 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> (((0 : Int) <= (Znth j (l1) (0 : Int))) ∧ ((Znth j (l1) (0 : Int)) <= (n - 1)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp34 : ((sum + (Znth i l1 (0 : Int))) = (ZSum (((@sublist Int) ((0 : Int)) ((i + 1)) ((l1)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd,nx,tlst,rows,out,l1,tp0,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hp31,hp32,hp33,hp34,hsp heap hh⟩

theorem proof_of_solver_entail_wit_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_14 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_entail_wit_14
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows out l1 v i tp0 sum __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have he:i=s:=by omega
  have hmin:=fair_min n s k tree_edges goods v tp0 l1 (by omega) (by omega) H13 H11 H32
    (by intro j hj;exact (H33 j hj).2) H34 H31
  have hsum:ZSum (sublist 0 s l1)=sum:=by rw[←he];exact H36.symm
  rw[hsum] at hmin
  have hout:=out_push n s v tree_edges goods out sum H20 H29 hmin
  have hl:=push_length out sum
  have hsp:
    (naive_C_Rules.Int64Array.seg cost 1 (v + 1) (out ++ (sum :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg cost (v + 1) (n + 1))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full ( &( "tmp_" ) ) k l1)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 rows)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 (v + 1) (out++[sum]))
  ** (naive_C_Rules.Int64Array.undef_seg cost (v + 1) (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full ( &( "tmp_" ) ) k (l1))
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 (rows)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : (Pre k s tree_edges goods) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : (m <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (1 <= s) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : (s <= k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (k <= 100) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (k <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < n)) -> ((1 <= (Znth i_2 goods (0 : Int))) ∧ ((Znth i_2 goods (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((((1 <= ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (1 <= ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))))) ∧ (((@Prod.snd Int Int) ((Znth i_2 tree_edges __default))) <= n)) ∧ (((@Prod.fst Int Int) ((Znth i_2 tree_edges __default))) ≠ ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (n = ((@Zlength Int) (goods))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : (m = ((@Zlength (Int × Int)) (tree_edges))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (((@Zlength Int) (edge_u)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (((@Zlength Int) (edge_v)) = m) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < m)) -> (((Znth i_2 edge_u (0 : Int)) = ((@Prod.fst Int Int) ((Znth i_2 tree_edges __default)))) ∧ ((Znth i_2 edge_v (0 : Int)) = ((@Prod.snd Int Int) ((Znth i_2 tree_edges __default)))))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (2 <= (v + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : ((v + 1) <= (n + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (((@Zlength Int) ((out++[sum]))) = ((v + 1) - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp19 : (((@Zlength Int) ((hd))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp20 : (((@Zlength Int) ((nx))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp21 : (((@Zlength Int) ((tlst))) = (2 * m)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp22 : (((@Zlength (List Int)) ((rows))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp23 : forall (cc : Int), ((((0 : Int) <= cc) ∧ (cc < 105)) -> (((@Zlength Int) ((Znth cc (rows) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp24 : (BfsRows n tree_edges goods (rows) (k + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp25 : (OutPrefix n s tree_edges goods (out++[sum]) ((v + 1) - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp26 : (((@Zlength Int) ((l1))) = k) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hd,nx,tlst,rows,out++[sum],l1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hsp heap hh⟩

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_goal.solver_return_wit_1
  left
  intro tree_edges goods edge_u edge_v n m k s a eu ev cost hd nx tlst rows out tmpl v __default __default_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have he:v=n+1:=by omega
  have hs:Spec k s tree_edges goods out:=by
    refine ⟨by omega,?_⟩
    intro i hi
    have ho:=H27 i (by omega)
    rw[H13] at ho
    exact ho
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 v out)
  ** (naive_C_Rules.Int64Array.undef_seg cost v (n + 1))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) hd)
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) nx)
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) tlst)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full ( &( "tmp_" ) ) k tmpl)
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 rows)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) goods)
  ** (naive_C_Rules.IntArray.full eu m edge_u)
  ** (naive_C_Rules.IntArray.full ev m edge_v)
  ** (naive_C_Rules.Int64Array.seg cost 1 (n + 1) (out))
  ** (naive_C_Rules.IntArray.seg ( &( "head_" ) ) 1 (n + 1) (hd))
  ** (naive_C_Rules.IntArray.full ( &( "nxt_" ) ) (2 * m) (nx))
  ** (naive_C_Rules.IntArray.full ( &( "to_" ) ) (2 * m) (tlst))
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_" ) ) n)
  ** (naive_C_Rules.IntArray.full ( &( "tmp_" ) ) k (tmpl))
  ** (naive_C_Rules.IntArray2.full ( &( "dist_" ) ) 105 100005 (rows)) := by
    generalize hCap : (100005:Int)=cap
    generalize hRows : (105:Int)=rowCount
    try simp only[Int.sub_self,Int.mul_zero]
    rw[he]
    sep_apply (naive_C_Rules.Int64Array.undef_seg_empty cost (n+1)).1
    cancel
    all_goals first | exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp | exact naive_C_Rules.toContext.derivable1_sepcon_emp_r emp
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_lib.Spec  k s tree_edges goods (out)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (((@Zlength Int) ((out))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (((@Zlength (List Int)) ((rows))) = 105) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : forall (c : Int), ((((0 : Int) <= c) ∧ (c < 105)) -> (((@Zlength Int) ((Znth c (rows) __default_2))) = 100005)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨out,hd,nx,tlst,tmpl,rows,hp0,hp1,hp2,hp3,hsp heap hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P051_986A_fair_proof_manual
