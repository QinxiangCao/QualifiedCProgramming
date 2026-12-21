import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


private theorem int_bytes (p : Int) :
    naive_C_Rules.undef_store_int p |-- naive_C_Rules.UCharArray.undef_full p 4 := by
  refine naive_C_Rules.toContext.derivable1_trans _ _ _ (naive_C_Rules.undef_store_int_undef_store_char p).1 ?_
  change _ |-- naive_C_Rules.undef_store_uchar (p+0) ** (naive_C_Rules.undef_store_uchar (p+1) ** (naive_C_Rules.undef_store_uchar (p+2) ** (naive_C_Rules.undef_store_uchar (p+3) ** (“ ((4:Int)=4) ” && emp))))
  rw[Int.add_zero]
  entailer!

private theorem bytes_int (p : Int) (ha : aligned_4 p) :
    naive_C_Rules.UCharArray.full p 4 [0,0,0,0] |-- naive_C_Rules.store_int p 0 := by
  apply naive_C_Rules.toContext.derivable1_trans _ _ _ _ (naive_C_Rules.store_int_store_char p 0).2
  change naive_C_Rules.store_uchar (p+0) 0 ** (naive_C_Rules.store_uchar (p+1) 0 ** (naive_C_Rules.store_uchar (p+2) 0 ** (naive_C_Rules.store_uchar (p+3) 0 ** (“ ((4:Int)=4) ” && emp)))) |-- _
  rw[Int.add_zero]
  Exists (0:Int) (0:Int) (0:Int) (0:Int)
  have hm : DerivedPredSig.merge_int naive_C_Rules.Endian 0 0 0 0 0 := by rfl
  have hz : valid_signed_value 1 0 := by constructor <;> decide
  entailer!

private theorem undef_int_array (k : Nat) (p : Int) :
    naive_C_Rules.IntArray.undef_full p k |-- naive_C_Rules.UCharArray.undef_full p (4*k) := by
  induction k generalizing p with
  | zero =>
    change naive_C_Rules.IntArray.undef_full p 0 |-- naive_C_Rules.UCharArray.undef_full p 0
    rel_rw [naive_C_Rules.IntArray.undef_full_empty p,naive_C_Rules.UCharArray.undef_full_empty p]
    entailer!
  | succ k ih =>
    rw [Nat.cast_add,Nat.cast_one]
    rel_rw [naive_C_Rules.IntArray.undef_full_unfold p (k:Int) [] (by omega)]
    sep_apply naive_C_Rules.IntArray.undef_seg_to_undef_full p 1 (k+1)
    simp only [Int.zero_mul,Int.add_zero,Int.one_mul,Int.add_sub_cancel]
    change naive_C_Rules.IntArray.undef_full (p+4) (k:Int) ** naive_C_Rules.undef_store_int p |-- _
    sep_apply int_bytes p
    sep_apply ih (p+4)
    have hm:=naive_C_Rules.UCharArray.undef_full_merge_to_undef_full p 4 (4*((k:Int)+1)) (by omega)
    change naive_C_Rules.UCharArray.undef_full p 4 ** naive_C_Rules.UCharArray.undef_full (p+4*1) (4*((k:Int)+1)-4) |-- _ at hm
    simp only [Int.mul_one] at hm
    rw[show 4*((k:Int)+1)-4=4*(k:Int) by omega] at hm
    sep_apply hm
    entailer!

private theorem int_array_align (p n : Int) (hn : 1≤n) :
    naive_C_Rules.IntArray.undef_full p n |-- “ (aligned_4 p) ” := by
  rw[show n=(n-1)+1 by omega]
  rel_rw [naive_C_Rules.IntArray.undef_full_unfold p (n-1) [] (by omega)]
  simp only [Int.zero_mul,Int.add_zero]
  sep_apply naive_C_Rules.valid_undef_store_int p
  entailer!
  have hh:=a.2
  change Z.modulo p 4=0 at hh
  unfold Z.modulo at hh
  rw[Int.fmod_eq_emod_of_nonneg p (by omega)] at hh
  exact hh

private theorem zero_int_array (k : Nat) (p : Int) (ha : aligned_4 p) :
    naive_C_Rules.UCharArray.full p (4*k) (List.replicate (4*k) 0) |--
      naive_C_Rules.IntArray.full p k (List.replicate k 0) := by
  induction k generalizing p with
  | zero =>
    change naive_C_Rules.UCharArray.full p 0 [] |-- naive_C_Rules.IntArray.full p 0 []
    rel_rw [naive_C_Rules.UCharArray.full_empty p 0,naive_C_Rules.IntArray.full_empty p 0]
    entailer!
  | succ k ih =>
    have hrep : List.replicate (4*(k+1)) (0:Int)=[0,0,0,0]++List.replicate (4*k) 0 := by
      rw[show 4*(k+1)=4+4*k by omega,List.replicate_add]
      rfl
    rw[hrep]
    have hs:=naive_C_Rules.UCharArray.full_split_to_full p 4 (4*((k+1:Nat):Int))
      ([0,0,0,0]++List.replicate (4*k) 0) (by omega)
    have hl : Zlength ([0,0,0,0]:List Int)=4 := rfl
    have ht : Zlength (List.replicate (4*k) (0:Int))=4*(k:Int) := by
      change ((List.replicate (4*k) (0:Int)).length:Int)=4*(k:Int)
      rw[List.length_replicate];omega
    rw[←hl,sublist_app_exact1] at hs
    rw[hl] at hs
    have hr : sublist 4 (4*((k+1:Nat):Int)) ([0,0,0,0]++List.replicate (4*k) (0:Int))=List.replicate (4*k) 0 := by
      rw[sublist_split_app_r 4 (4*((k+1:Nat):Int)) 4 [0,0,0,0] (List.replicate (4*k) 0) hl (by omega)]
      rw[Int.sub_self]
      rw[show 4*((k+1:Nat):Int)-4=4*(k:Int) by omega]
      exact sublist_self _ _ ht.symm
    rw[hr] at hs
    change _ |-- naive_C_Rules.UCharArray.full p 4 [0,0,0,0] ** naive_C_Rules.UCharArray.full (p+4*1) (4*((k+1:Nat):Int)-4) (List.replicate (4*k) 0) at hs
    simp only [Int.mul_one] at hs
    rw[show 4*((k+1:Nat):Int)-4=4*(k:Int) by omega] at hs
    sep_apply hs
    sep_apply bytes_int p ha
    have ha' : aligned_4 (p+4) := by
      unfold aligned_4 at *
      rw[Int.add_emod_right];exact ha
    sep_apply ih (p+4) ha'
    rw[List.replicate_succ]
    rel_rw [naive_C_Rules.IntArray.full_unfold p ((k+1:Nat):Int) (List.replicate k 0) 0]
    have ht':=(naive_C_Rules.IntArray.seg_0_shift p 1 ((k+1:Nat):Int) (List.replicate k 0)).2
    change naive_C_Rules.IntArray.full (p+4) ((k+1:Nat)-1) (List.replicate k 0) |-- _ at ht'
    rw[show ((k+1:Nat):Int)-1=(k:Int) by omega] at ht'
    sep_apply ht'
    change _ ** (p # Int |-> 0) |-- (p # Int |-> 0) ** _
    cancel


private noncomputable def canonical_solver_safety_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
  ** (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (naive_C_Rules.IntArray.full cnt n counts)
|--
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int)))) ”
) ∨
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
  ** (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** ((( &( "shift" ) )) # Int |->_)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (naive_C_Rules.IntArray.full cnt n counts)
|--
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_safety_wit_3 := by
  change canonical_solver_safety_wit_3
  unfold canonical_solver_safety_wit_3
  right
  intro a b pa pb n cnt pa_spec pb_spec counts v H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have ha:=H9.2.2.2 v ⟨H7,H1⟩
  have hb:=H10.2.2.2 v ⟨H7,H1⟩
  have h : Znth v pa_spec 0-Znth v pb_spec 0≤2147483647 ∧ -2147483648≤Znth v pa_spec 0-Znth v pb_spec 0 := by omega
  exact h

private noncomputable def canonical_solver_safety_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (naive_C_Rules.IntArray.full cnt n counts)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
|--
  “ (((Znth shift counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth shift counts (0 : Int)) + 1)) ”
) ∨
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (naive_C_Rules.IntArray.full cnt n counts)
  ** ((( &( "pa" ) )) # Ptr |-> (pa))
  ** ((( &( "pb" ) )) # Ptr |-> (pb))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "shift" ) )) # Int |-> (shift))
  ** (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
|--
  “ (((Znth shift counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth shift counts (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_safety_wit_6 := by
  change canonical_solver_safety_wit_6
  unfold canonical_solver_safety_wit_6
  right
  intro a b pa pb n cnt pa_spec pb_spec counts v shift H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have hc:=(H13.2.2 shift ⟨H8,H9⟩).2
  have h : Znth shift counts 0+1≤2147483647 ∧ -2147483648≤Znth shift counts 0+1 := by omega
  exact h

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH9 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
  ** (naive_C_Rules.IntArray.undef_full cnt n)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n))) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (aligned_4 cnt) ” &&
  “ (((@Zlength Int) (pa_spec_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pb_spec_2)) = (n + 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec_2 (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec_2 (0 : Int)) = i))) ”
  &&  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec_2)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec_2)
  ** (naive_C_Rules.UCharArray.undef_full cnt (sizeof(INT) * n))
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH9 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (naive_C_Rules.IntArray.undef_full cnt n)
|--
  “ (aligned_4 cnt) ”
  &&  (naive_C_Rules.UCharArray.undef_full cnt (sizeof(INT) * n))
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro a b n cnt pa_spec pb_spec H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  have ha:=int_array_align cnt n H2 state hh
  have hs:=undef_int_array n.toNat cnt
  rw[Int.toNat_of_nonneg (show 0≤n by omega)] at hs
  exact ⟨ha,hs state hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH10 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (naive_C_Rules.UCharArray.full cnt (sizeof(INT) * n) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * n))))
  ** (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n))) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (aligned_4 cnt) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ”
  &&  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec_2)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec_2)
  ** (naive_C_Rules.IntArray.full cnt n ((@repeat_Z Int) ((0 : Int)) (n)))
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (((@Zlength Int) (pa_spec)) = (n + 1))) (PreH10 : (((@Zlength Int) (pb_spec)) = (n + 1))) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i)))) ,
  (naive_C_Rules.UCharArray.full cnt (sizeof(INT) * n) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * n))))
|--
  “ (PositionTable b pb_spec n) ” &&
  “ (PositionTable a pa_spec n) ”
  &&  (naive_C_Rules.IntArray.full cnt n ((@repeat_Z Int) ((0 : Int)) (n)))
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro a b n cnt pa_spec pb_spec H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have hpa : a.Perm (SumLib.Zrange 1 (n+1)) := by have hp:=H2.1;rw[←H7] at hp;exact hp
  have hpb : b.Perm (SumLib.Zrange 1 (n+1)) := by have hp:=H2.2;rw[H8] at hp;exact hp
  have ha:=position_table a pa_spec n H7.symm H10 hpa H5 (fun i hi=>(H12 i hi).1)
  have hb:=position_table b pb_spec n H8 H11 hpb H6 (fun i hi=>(H12 i hi).2)
  have hs:=zero_int_array n.toNat cnt H9
  rw[Int.toNat_of_nonneg (show 0≤n by omega)] at hs
  have hc : (4*n).toNat=4*n.toNat := by omega
  change naive_C_Rules.UCharArray.full cnt (4*n) (List.replicate (4*n).toNat 0) state at hh
  rw[hc] at hh
  exact ⟨hb,ha,hs state hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) ,
  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
  ** (naive_C_Rules.IntArray.full cnt n ((@repeat_Z Int) ((0 : Int)) (n)))
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n 1 counts) ”
  &&  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec_2)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec_2)
  ** (naive_C_Rules.IntArray.full cnt n counts)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i a (0 : Int))) ∧ ((Znth i a (0 : Int)) <= n)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i b (0 : Int))) ∧ ((Znth i b (0 : Int)) <= n)))) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (aligned_4 cnt)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) ,
  TT && emp 
|--
  “ (RotationTallyPrefix pa_spec pb_spec n 1 ((@repeat_Z Int) ((0 : Int)) (n))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro a b n cnt pa_spec pb_spec H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  exact ⟨tally_initial pa_spec pb_spec n (by omega),hh.2⟩

private noncomputable def canonical_solver_entail_wit_4_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
  ** (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full cnt n counts)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ ((0 : Int) <= (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n)) ” &&
  “ ((((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) < n) ” &&
  “ ((((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) = (Z.rem (((Znth v pa_spec_2 (0 : Int)) - (Znth v pb_spec_2 (0 : Int))) + n) n)) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n v counts_2) ”
  &&  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec_2)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec_2)
  ** (naive_C_Rules.IntArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  TT && emp 
|--
  “ ((((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n)) ” &&
  “ ((0 : Int) <= (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_entail_wit_4_1 := by
  change canonical_solver_entail_wit_4_1
  unfold canonical_solver_entail_wit_4_1
  right
  intro a b n pa_spec pb_spec counts v H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have ha:=H10.2.2.2 v ⟨H8,H2⟩
  have hb:=H11.2.2.2 v ⟨H8,H2⟩
  have hp : 0≤Znth v pa_spec 0-Znth v pb_spec 0+n := by omega
  have hr : Znth v pa_spec 0-Znth v pb_spec 0+n=Z.rem (Znth v pa_spec 0-Znth v pb_spec 0+n) n := by
    unfold Z.rem
    rw[Int.tmod_eq_emod_of_nonneg hp,Int.emod_eq_of_lt hp (by omega)]
  exact ⟨hr,hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_4_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) >= (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
  ** (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full cnt n counts)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= v) ” &&
  “ (v <= n) ” &&
  “ ((0 : Int) <= ((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int)))) ” &&
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < n) ” &&
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) = (Z.rem (((Znth v pa_spec_2 (0 : Int)) - (Znth v pb_spec_2 (0 : Int))) + n) n)) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n v counts_2) ”
  &&  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec_2)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec_2)
  ** (naive_C_Rules.IntArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) >= (0 : Int))) (PreH2 : (v <= n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1))) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  TT && emp 
|--
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n)) ” &&
  “ (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) < n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_entail_wit_4_2 := by
  change canonical_solver_entail_wit_4_2
  unfold canonical_solver_entail_wit_4_2
  right
  intro a b n pa_spec pb_spec counts v H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have ha:=H10.2.2.2 v ⟨H8,H2⟩
  have hb:=H11.2.2.2 v ⟨H8,H2⟩
  have hp : Znth v pa_spec 0-Znth v pb_spec 0<n := by omega
  have hr : Znth v pa_spec 0-Znth v pb_spec 0=Z.rem (Znth v pa_spec 0-Znth v pb_spec 0+n) n := by
    unfold Z.rem
    rw[Int.tmod_eq_emod_of_nonneg (by omega),Int.add_emod_right,Int.emod_eq_of_lt H1 hp]
  exact ⟨hr,hp,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (naive_C_Rules.IntArray.full cnt n ((@replace_Znth Int) (shift) (((Znth shift counts (0 : Int)) + 1)) (counts)))
  ** (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ (1 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (v + 1) counts_2) ”
  &&  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec_2)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec_2)
  ** (naive_C_Rules.IntArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) (shift : Int) ,
forall (PreH1 : (Pre a b)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (a)))) (PreH5 : (((@Zlength Int) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : ((0 : Int) <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = (Z.rem (((Znth v pa_spec (0 : Int)) - (Znth v pb_spec (0 : Int))) + n) n))) (PreH11 : (PositionTable a pa_spec n)) (PreH12 : (PositionTable b pb_spec n)) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  TT && emp 
|--
  “ (RotationTallyPrefix pa_spec pb_spec n (v + 1) ((@replace_Znth Int) (shift) (((Znth shift counts (0 : Int)) + 1)) (counts))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro a b n pa_spec pb_spec counts v shift H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have ha:=H11.2.2.2 v ⟨H6,H7⟩
  have hb:=H12.2.2.2 v ⟨H6,H7⟩
  have he : shift=(Znth v pa_spec 0-Znth v pb_spec 0)%n := by
    rw[H10]
    unfold Z.rem
    rw[Int.tmod_eq_emod_of_nonneg (by omega),Int.add_emod_right]
  exact ⟨tally_step pa_spec pb_spec counts n v shift H7 ⟨H8,H9⟩ he H13,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
  ** (naive_C_Rules.IntArray.full cnt n counts)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (n + 1) counts_2) ” &&
  “ (CountPrefixMaximum counts_2 (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec_2)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec_2)
  ** (naive_C_Rules.IntArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (v : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1))) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts)) ,
  TT && emp 
|--
  “ (CountPrefixMaximum counts (0 : Int) (0 : Int)) ” &&
  “ (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro a b n pa_spec pb_spec counts v H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have he : v=n+1 := by omega
  rw[he] at H11
  exact ⟨max_initial counts,H11,hh.2⟩

private noncomputable def canonical_solver_entail_wit_7_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  (naive_C_Rules.IntArray.full cnt n counts)
  ** (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ ((0 : Int) <= (s + 1)) ” &&
  “ ((s + 1) <= n) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (n + 1) counts_2) ” &&
  “ (CountPrefixMaximum counts_2 (s + 1) (Znth s counts (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec_2)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec_2)
  ** (naive_C_Rules.IntArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  TT && emp 
|--
  “ (CountPrefixMaximum counts (s + 1) (Znth s counts (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_entail_wit_7_1 := by
  change canonical_solver_entail_wit_7_1
  unfold canonical_solver_entail_wit_7_1
  right
  intro a b n pa_spec pb_spec counts s best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have hl:=H12.1
  exact ⟨max_step_gt counts s best (by omega) H13 H1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_7_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  (naive_C_Rules.IntArray.full cnt n counts)
  ** (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int), EX counts_2 : (List Int),
  “ (Pre a b) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (a))) ” &&
  “ (((@Zlength Int) (b)) = n) ” &&
  “ ((0 : Int) <= (s + 1)) ” &&
  “ ((s + 1) <= n) ” &&
  “ (PositionTable a pa_spec_2 n) ” &&
  “ (PositionTable b pb_spec_2 n) ” &&
  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (n + 1) counts_2) ” &&
  “ (CountPrefixMaximum counts_2 (s + 1) best) ”
  &&  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec_2)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec_2)
  ** (naive_C_Rules.IntArray.full cnt n counts_2)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : ((Znth s counts (0 : Int)) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (a)))) (PreH7 : (((@Zlength Int) (b)) = n)) (PreH8 : ((0 : Int) <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n)) (PreH11 : (PositionTable b pb_spec n)) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH13 : (CountPrefixMaximum counts s best)) ,
  TT && emp 
|--
  “ (CountPrefixMaximum counts (s + 1) best) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_entail_wit_7_2 := by
  change canonical_solver_entail_wit_7_2
  unfold canonical_solver_entail_wit_7_2
  right
  intro a b n pa_spec pb_spec counts s best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have hl:=H12.1
  exact ⟨max_step_le counts s best (by omega) H13 H1 (H12.2.2 s ⟨H8,H2⟩).2.1,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (a : (List Int)) (b : (List Int)) (pa : Int) (pb : Int) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : (s >= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : ((0 : Int) <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH12 : (CountPrefixMaximum counts s best)) ,
  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec)
  ** (naive_C_Rules.IntArray.full cnt n counts)
|--
  EX pa_spec_2 : (List Int), EX pb_spec_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib.Spec  a b best) ” &&
  “ (((@Zlength Int) (pa_spec_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pb_spec_2)) = (n + 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec_2 (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec_2 (0 : Int)) = i))) ”
  &&  (naive_C_Rules.IntArray.full pa (n + 1) pa_spec_2)
  ** (naive_C_Rules.IntArray.full pb (n + 1) pb_spec_2)
  ** (naive_C_Rules.IntArray.full_shape cnt n)
) ∨
(
forall (a : (List Int)) (b : (List Int)) (n : Int) (cnt : Int) (pa_spec : (List Int)) (pb_spec : (List Int)) (counts : (List Int)) (s : Int) (best : Int) ,
forall (PreH1 : (s >= n)) (PreH2 : (Pre a b)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (a)))) (PreH6 : (((@Zlength Int) (b)) = n)) (PreH7 : ((0 : Int) <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n)) (PreH10 : (PositionTable b pb_spec n)) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1) counts)) (PreH12 : (CountPrefixMaximum counts s best)) ,
  (naive_C_Rules.IntArray.full cnt n counts)
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (Znth i a (0 : Int)) pa_spec (0 : Int)) = i) ∧ ((Znth (Znth i b (0 : Int)) pb_spec (0 : Int)) = i))) ” &&
  “ (((@Zlength Int) (pb_spec)) = (n + 1)) ” &&
  “ (((@Zlength Int) (pa_spec)) = (n + 1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib.Spec  a b best) ”
  &&  (naive_C_Rules.IntArray.full_shape cnt n)
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro a b n cnt pa_spec pb_spec counts s best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have he : s=n := by omega
  rw[he] at H12
  exact ⟨fun i hi=>⟨(H9.2.2.1 i hi).2,(H10.2.2.1 i hi).2⟩,H10.2.1,H9.2.1,
    tally_max_spec a b pa_spec pb_spec n counts best H3 H2 H9 H10 H11 H12,
    naive_C_Rules.IntArray.full_to_full_shape cnt n counts state hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_proof_manual
