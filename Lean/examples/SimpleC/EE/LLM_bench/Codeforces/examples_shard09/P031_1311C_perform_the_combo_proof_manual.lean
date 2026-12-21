import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


private theorem int_bytes (p : Int) :
    naive_C_Rules.undef_store_int64 p |-- naive_C_Rules.UCharArray.undef_full p 8 := by
  have h:=SimpleC.SL.StoreAux.StoreLibSig.undef_store_integer_as_chars naive_C_Rules.Arch naive_C_Rules.toSeparationLogicSig 8 4 p #v[0,0,0,0,0,0,0,0] (by decide)
  refine naive_C_Rules.toContext.derivable1_trans _ _ _ h.1 ?_
  change _ |-- (naive_C_Rules.undef_store_uchar (p+0) ** (naive_C_Rules.undef_store_uchar (p+1) ** (naive_C_Rules.undef_store_uchar (p+2) ** (naive_C_Rules.undef_store_uchar (p+3) ** (naive_C_Rules.undef_store_uchar (p+4) ** (naive_C_Rules.undef_store_uchar (p+5) ** (naive_C_Rules.undef_store_uchar (p+6) ** (naive_C_Rules.undef_store_uchar (p+7) ** (“ ((8:Int)=8) ” && emp)))))))))
  simp only[SimpleC.SL.StoreAux.StoreLibSig.store_bytes_as,Int.add_assoc,Int.add_zero]
  entailer!

private theorem bytes_int (p : Int) (ha : aligned_4 p) :
    naive_C_Rules.UCharArray.full p 8 [0,0,0,0,0,0,0,0] |-- naive_C_Rules.store_int64 p 0 := by
  apply naive_C_Rules.toContext.derivable1_trans _ _ _ _ (naive_C_Rules.store_int64_store_uchar p 0).2
  change (naive_C_Rules.store_uchar (p+0) 0 ** (naive_C_Rules.store_uchar (p+1) 0 ** (naive_C_Rules.store_uchar (p+2) 0 ** (naive_C_Rules.store_uchar (p+3) 0 ** (naive_C_Rules.store_uchar (p+4) 0 ** (naive_C_Rules.store_uchar (p+5) 0 ** (naive_C_Rules.store_uchar (p+6) 0 ** (naive_C_Rules.store_uchar (p+7) 0 ** (“ ((8:Int)=8) ” && emp))))))))) |-- _
  rw[Int.add_zero]
  Exists (0:Int) (0:Int) (0:Int) (0:Int) (0:Int) (0:Int) (0:Int) (0:Int)
  have hm : DerivedPredSig.merge_int64 naive_C_Rules.Endian 0 0 0 0 0 0 0 0 0 := by rfl
  entailer!

private theorem undef_int_array (k : Nat) (p : Int) :
    naive_C_Rules.Int64Array.undef_full p k |-- naive_C_Rules.UCharArray.undef_full p (8*k) := by
  induction k generalizing p with
  | zero =>
    change naive_C_Rules.Int64Array.undef_full p 0 |-- naive_C_Rules.UCharArray.undef_full p 0
    rel_rw [naive_C_Rules.Int64Array.undef_full_empty p,naive_C_Rules.UCharArray.undef_full_empty p]
    entailer!
  | succ k ih =>
    rw [Nat.cast_add,Nat.cast_one]
    rel_rw [naive_C_Rules.Int64Array.undef_full_unfold p (k:Int) [] (by omega)]
    sep_apply naive_C_Rules.Int64Array.undef_seg_to_undef_full p 1 (k+1)
    simp only [Int.zero_mul,Int.add_zero,Int.one_mul,Int.add_sub_cancel]
    change naive_C_Rules.Int64Array.undef_full (p+8) (k:Int) ** naive_C_Rules.undef_store_int64 p |-- _
    sep_apply int_bytes p
    sep_apply ih (p+8)
    have hm:=naive_C_Rules.UCharArray.undef_full_merge_to_undef_full p 8 (8*((k:Int)+1)) (by omega)
    change naive_C_Rules.UCharArray.undef_full p 8 ** naive_C_Rules.UCharArray.undef_full (p+8*1) (8*((k:Int)+1)-8) |-- _ at hm
    simp only [Int.mul_one] at hm
    rw[show 8*((k:Int)+1)-8=8*(k:Int) by omega] at hm
    sep_apply hm
    entailer!

private theorem int_array_align (p n : Int) (hn : 1≤n) :
    naive_C_Rules.Int64Array.undef_full p n |-- “ (aligned_4 p) ” := by
  rw[show n=(n-1)+1 by omega]
  rel_rw [naive_C_Rules.Int64Array.undef_full_unfold p (n-1) [] (by omega)]
  simp only [Int.zero_mul,Int.add_zero]
  sep_apply naive_C_Rules.valid_undef_store_int64 p
  entailer!
  have hh:=a.2
  change Z.modulo p 4=0 at hh
  unfold Z.modulo at hh
  rw[Int.fmod_eq_emod_of_nonneg p (by omega)] at hh
  exact hh

private theorem zero_int_array (k : Nat) (p : Int) (ha : aligned_4 p) :
    naive_C_Rules.UCharArray.full p (8*k) (List.replicate (8*k) 0) |--
      naive_C_Rules.Int64Array.full p k (List.replicate k 0) := by
  induction k generalizing p with
  | zero =>
    change naive_C_Rules.UCharArray.full p 0 [] |-- naive_C_Rules.Int64Array.full p 0 []
    rel_rw [naive_C_Rules.UCharArray.full_empty p 0,naive_C_Rules.Int64Array.full_empty p 0]
    entailer!
  | succ k ih =>
    have hrep : List.replicate (8*(k+1)) (0:Int)=[0,0,0,0,0,0,0,0]++List.replicate (8*k) 0 := by
      rw[show 8*(k+1)=8+8*k by omega,List.replicate_add]
      rfl
    rw[hrep]
    have hs:=naive_C_Rules.UCharArray.full_split_to_full p 8 (8*((k+1:Nat):Int))
      ([0,0,0,0,0,0,0,0]++List.replicate (8*k) 0) (by omega)
    have hl : Zlength ([0,0,0,0,0,0,0,0]:List Int)=8 := rfl
    have ht : Zlength (List.replicate (8*k) (0:Int))=8*(k:Int) := by
      change ((List.replicate (8*k) (0:Int)).length:Int)=8*(k:Int)
      rw[List.length_replicate];omega
    rw[←hl,sublist_app_exact1] at hs
    rw[hl] at hs
    have hr : sublist 8 (8*((k+1:Nat):Int)) ([0,0,0,0,0,0,0,0]++List.replicate (8*k) (0:Int))=List.replicate (8*k) 0 := by
      rw[sublist_split_app_r 8 (8*((k+1:Nat):Int)) 8 [0,0,0,0,0,0,0,0] (List.replicate (8*k) 0) hl (by omega)]
      rw[Int.sub_self]
      rw[show 8*((k+1:Nat):Int)-8=8*(k:Int) by omega]
      exact sublist_self _ _ ht.symm
    rw[hr] at hs
    change _ |-- naive_C_Rules.UCharArray.full p 8 [0,0,0,0,0,0,0,0] ** naive_C_Rules.UCharArray.full (p+8*1) (8*((k+1:Nat):Int)-8) (List.replicate (8*k) 0) at hs
    simp only [Int.mul_one] at hs
    rw[show 8*((k+1:Nat):Int)-8=8*(k:Int) by omega] at hs
    sep_apply hs
    sep_apply bytes_int p ha
    have ha' : aligned_4 (p+8) := by
      unfold aligned_4 at *
      omega
    sep_apply ih (p+8) ha'
    rw[List.replicate_succ]
    rel_rw [naive_C_Rules.Int64Array.full_unfold p ((k+1:Nat):Int) (List.replicate k 0) 0]
    have ht':=(naive_C_Rules.Int64Array.seg_0_shift p 1 ((k+1:Nat):Int) (List.replicate k 0)).2
    change naive_C_Rules.Int64Array.full (p+8) ((k+1:Nat)-1) (List.replicate k 0) |-- _ at ht'
    rw[show ((k+1:Nat):Int)-1=(k:Int) by omega] at ht'
    sep_apply ht'
    change _ ** (p # Int64 |-> 0) |-- (p # Int64 |-> 0) ** _
    cancel


private theorem zero_int_array_z (n p : Int) (hn : 0≤n) (ha : aligned_4 p) :
    naive_C_Rules.UCharArray.full p (8*n) (repeat_Z 0 (8*n)) |-- naive_C_Rules.Int64Array.full p n (repeat_Z 0 n) := by
  have hs:=zero_int_array n.toNat p ha
  rw[Int.toNat_of_nonneg hn] at hs
  change naive_C_Rules.UCharArray.full p (8*n) (List.replicate (8*n).toNat 0) |-- naive_C_Rules.Int64Array.full p n (List.replicate n.toNat 0)
  rw[show (8*n).toNat=8*n.toNat by omega]
  exact hs

private noncomputable def canonical_memset_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (dst : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (c = (0 : Int))) (PreH3 : (aligned_4 dst)) ,
  (naive_C_Rules.UCharArray.undef_full dst n)
|--
  “ ((0 : Int) <= n) ” &&
  “ (c = (0 : Int)) ” &&
  “ (aligned_4 dst) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (naive_C_Rules.UCharArray.full dst (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((0 : Int))))
  ** (naive_C_Rules.UCharArray.undef_seg dst (0 : Int) n)
) ∨
(
forall (dst : Int) (c : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (c = (0 : Int))) (PreH3 : (aligned_4 dst)) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

theorem proof_of_memset_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.memset_entail_wit_1 := by
  change canonical_memset_entail_wit_1
  unfold canonical_memset_entail_wit_1
  right
  intro dst c n H1 H2 H3 state hh
  exact ⟨rfl,hh.2⟩

private noncomputable def canonical_memset_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  (naive_C_Rules.UCharArray.full dst (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ (c :: (@List.nil Int))))
  ** (naive_C_Rules.UCharArray.undef_seg dst (i + 1) n)
|--
  “ ((0 : Int) <= n) ” &&
  “ (c = (0 : Int)) ” &&
  “ (aligned_4 dst) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ”
  &&  (naive_C_Rules.UCharArray.full dst (i + 1) ((@repeat_Z Int) ((0 : Int)) ((i + 1))))
  ** (naive_C_Rules.UCharArray.undef_seg dst (i + 1) n)
) ∨
(
forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_memset_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.memset_entail_wit_2 := by
  change canonical_memset_entail_wit_2
  unfold canonical_memset_entail_wit_2
  right
  intro dst c n i H1 H2 H3 H4 H5 H6 state hh
  have he : repeat_Z (0:Int) i++[0]=repeat_Z 0 (i+1) := by
    unfold repeat_Z
    rw[show (i+1).toNat=i.toNat+1 by omega,List.replicate_add]
    rfl
  exact ⟨he,hh.2⟩

private noncomputable def canonical_memset_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  (naive_C_Rules.UCharArray.full dst i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (naive_C_Rules.UCharArray.undef_seg dst i n)
|--
  “ (dst = dst) ” &&
  “ (aligned_4 dst) ”
  &&  (naive_C_Rules.UCharArray.full dst n ((@repeat_Z Int) ((0 : Int)) (n)))
) ∨
(
forall (dst : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (c = (0 : Int))) (PreH4 : (aligned_4 dst)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) ,
  (naive_C_Rules.UCharArray.full dst i ((@repeat_Z Int) ((0 : Int)) (i)))
|--
  (naive_C_Rules.UCharArray.full dst n ((@repeat_Z Int) ((0 : Int)) (n)))
)

theorem proof_of_memset_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.memset_return_wit_1 := by
  change canonical_memset_return_wit_1
  unfold canonical_memset_return_wit_1
  right
  intro dst c n i H1 H2 H3 H4 H5 H6 state hh
  have he : i=n := by omega
  rw[he] at hh
  exact hh

private noncomputable def canonical_solver_safety_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (naive_C_Rules.IntArray.full p m tries)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.undef_full cnt 26)
|--
  “ (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) ”
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (naive_C_Rules.IntArray.full p m tries)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Ptr |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.undef_full cnt 26)
|--
  “ (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) ”
)

theorem proof_of_solver_safety_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.solver_safety_wit_10 := by
  change canonical_solver_safety_wit_10
  unfold canonical_solver_safety_wit_10
  right
  intro text tries s n p m cnt diff_l i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have hp:=H7 i ⟨H10,H1⟩
  have hl:=H12.1
  have he : Znth (Znth i tries 0) (replace_Znth 0 (Znth 0 diff_l 0+1) diff_l) 0=Znth (Znth i tries 0) diff_l 0 :=
    Znth_replace_Znth_Diff 0 diff_l 0 (Znth i tries 0) _ (by omega) (by omega) (by omega)
  have hb:=H13 (Znth i tries 0) (by omega)
  have hb' : Znth (Znth i tries 0) (replace_Znth 0 (Znth 0 diff_l 0+1) diff_l) 0-1≤9223372036854775807 ∧
    -9223372036854775808≤Znth (Znth i tries 0) (replace_Znth 0 (Znth 0 diff_l 0+1) diff_l) 0-1 := by rw[he];omega
  exact hb'

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i tries (0 : Int))) ∧ ((Znth i tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.undef_full cnt 26)
  ** (naive_C_Rules.Int64Array.undef_full ( &( "diff" ) ) (n + 1))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.undef_full cnt 26)
  ** (naive_C_Rules.UCharArray.undef_full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)))
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i tries (0 : Int))) ∧ ((Znth i tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) ,
  (naive_C_Rules.Int64Array.undef_full ( &( "diff" ) ) (n + 1))
|--
  “ (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) ”
  &&  (naive_C_Rules.UCharArray.undef_full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)))
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro text tries n m H1 H2 H3 H4 H5 H6 H7 H8 state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only[Int.zero_mul,Int.add_zero]
  have ha:=int_array_align (&("diff")) (n+1) (by omega) state hh
  have hs:=undef_int_array (n+1).toNat (&("diff"))
  rw[Int.toNat_of_nonneg (show 0≤n+1 by omega)] at hs
  exact ⟨ha,hs state hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) (PreH2 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (m = ((@Zlength Int) (tries)))) (PreH11 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  (naive_C_Rules.UCharArray.full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT64) * (n + 1)))))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.undef_full cnt 26)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64)))) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.undef_full cnt 26)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) (PreH2 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (m = ((@Zlength Int) (tries)))) (PreH11 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  (naive_C_Rules.UCharArray.full (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))) (sizeof(INT64) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT64) * (n + 1)))))
|--
  (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro text tries n m retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only[Int.zero_mul,Int.add_zero] at H2 hh
  exact zero_int_array_z (n+1) (&("diff")) (by omega) H2 state hh

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.undef_full cnt 26)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
|--
  EX diff_l : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (DifferencePrefix tries n (0 : Int) diff_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(0 : Int)) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (0 : Int)))) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.undef_full cnt 26)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (aligned_4 (( &( "diff" ) ) + ((0 : Int) * sizeof(INT64))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(0 : Int)) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int)) <= (0 : Int)))) ” &&
  “ (DifferencePrefix tries n (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((n + 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro text tries n m H1 H2 H3 H4 H5 H6 H7 H8 H9 state hh
  refine ⟨?_,difference_zero tries n (by omega),hh.2⟩
  intro k hk
  change -0≤Znth k (List.replicate (n+1).toNat 0) 0 ∧ Znth k (List.replicate (n+1).toNat 0) 0≤0
  rw[Znth_repeat 0 (n+1).toNat k]
  omega

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))))
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.Int64Array.undef_full cnt 26)
|--
  EX diff_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (DifferencePrefix tries n (i + 1) diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(i + 1)) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (i + 1)))) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.undef_full cnt 26)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(i + 1)) <= (Znth k ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))) (0 : Int)) <= (i + 1)))) ” &&
  “ (DifferencePrefix tries n (i + 1) ((@replace_Znth Int) ((Znth i tries (0 : Int))) (((Znth (Znth i tries (0 : Int)) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) - 1)) (((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro text tries n m diff_l i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have hp:=H7 i ⟨H10,H1⟩
  have hi : 0≤i ∧ i<Zlength tries := by omega
  have hs:=difference_step tries diff_l n i hi hp H12
  exact ⟨difference_bounds tries _ n (i+1) (by omega) hs,hs,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.undef_full cnt 26)
|--
  EX diff_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ (DifferenceReady tries n diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (m + 1)))) ” &&
  “ (aligned_4 cnt) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
  ** (naive_C_Rules.UCharArray.undef_full cnt (sizeof(INT64) * 26))
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (DifferencePrefix tries n i diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= i)))) ,
  (naive_C_Rules.Int64Array.undef_full cnt 26)
|--
  “ (aligned_4 cnt) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l)) (0 : Int)) <= (m + 1)))) ” &&
  “ (DifferenceReady tries n ((@replace_Znth Int) ((0 : Int)) (((Znth (0 : Int) diff_l (0 : Int)) + 1)) (diff_l))) ”
  &&  (naive_C_Rules.UCharArray.undef_full cnt (sizeof(INT64) * 26))
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro text tries n m cnt diff_l i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have he : i=Zlength tries := by omega
  rw[he] at H12
  have hr:=difference_ready tries diff_l n (by omega) H12
  have hb:=ready_bounds tries _ n hr
  rw[←H9] at hb
  exact ⟨int_array_align cnt 26 (by omega) state hh,hb,hr,undef_int_array 26 cnt state hh⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (aligned_4 cnt)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : (DifferenceReady tries n diff_l)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH12 : (aligned_4 cnt)) ,
  (naive_C_Rules.UCharArray.full cnt (sizeof(INT64) * 26) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT64) * 26))))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  EX diff_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ (DifferenceReady tries n diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (m + 1)))) ” &&
  “ (aligned_4 cnt) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
  ** (naive_C_Rules.Int64Array.full cnt 26 ((@repeat_Z Int) ((0 : Int)) (26)))
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (aligned_4 cnt)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : (DifferenceReady tries n diff_l)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH12 : (aligned_4 cnt)) ,
  (naive_C_Rules.UCharArray.full cnt (sizeof(INT64) * 26) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT64) * 26))))
|--
  (naive_C_Rules.Int64Array.full cnt 26 ((@repeat_Z Int) ((0 : Int)) (26)))
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro text tries n m cnt diff_l H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  exact zero_int_array_z 26 cnt (by omega) H2 state hh

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (naive_C_Rules.Int64Array.full cnt 26 ((@repeat_Z Int) ((0 : Int)) (26)))
|--
  EX diff_l_2 : (List Int), EX out : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (DifferenceReady tries n diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (m + 1)))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (diff_l_2))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ (PartialSpec text tries (0 : Int) out) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= ((0 : Int) * (m + 1))))) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
  ** (naive_C_Rules.Int64Array.full cnt 26 out)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : (DifferenceReady tries n diff_l)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH11 : (aligned_4 cnt)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k ((@repeat_Z Int) ((0 : Int)) (26)) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) (26)) (0 : Int)) <= ((0 : Int) * (m + 1))))) ” &&
  “ (PartialSpec text tries (0 : Int) ((@repeat_Z Int) ((0 : Int)) (26))) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (diff_l))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro text tries n m cnt diff_l H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  have hp : ∀ i,0≤i ∧ i<Zlength tries → 1≤Znth i tries 0 := by
    intro i hi;exact (H6 i (by omega)).1
  refine ⟨?_,partial_zero text tries hp,rfl,hh.2⟩
  intro k hk
  change 0≤Znth k (List.replicate 26 0) 0 ∧ Znth k (List.replicate 26 0) 0≤0*(m+1)
  rw[Znth_repeat 0 26 k]
  omega

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.full cnt 26 out)
|--
  EX diff_l_2 : (List Int), EX out_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (DifferenceReady tries n diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (m + 1)))) ” &&
  “ ((cover + (Znth j diff_l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l_2))))) ” &&
  “ ((0 : Int) <= (cover + (Znth j diff_l (0 : Int)))) ” &&
  “ ((cover + (Znth j diff_l (0 : Int))) <= (m + 1)) ” &&
  “ (PartialSpec text tries j out_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out_2 (0 : Int))) ∧ ((Znth k out_2 (0 : Int)) <= (j * (m + 1))))) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
  ** (naive_C_Rules.Int64Array.full cnt 26 out_2)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  TT && emp 
|--
  “ ((cover + (Znth j diff_l (0 : Int))) <= (m + 1)) ” &&
  “ ((0 : Int) <= (cover + (Znth j diff_l (0 : Int)))) ” &&
  “ ((cover + (Znth j diff_l (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro text tries n m diff_l out j cover H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 state hh
  have hp : ∀ i,0≤i ∧ i<Zlength tries → 1≤Znth i tries 0 := by
    intro i hi;exact (H7 i (by omega)).1
  have hs:=coverage_step tries diff_l n j cover H12 ⟨H10,H1⟩ hp H14
  rw[←H9] at hs
  exact ⟨hs.2.2,hs.2.1,hs.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (naive_C_Rules.Int64Array.full cnt 26 ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out)))
  ** (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
|--
  EX diff_l_2 : (List Int), EX out_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (m = ((@Zlength Int) (tries))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (DifferenceReady tries n diff_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l_2 (0 : Int))) ∧ ((Znth k diff_l_2 (0 : Int)) <= (m + 1)))) ” &&
  “ (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l_2))))) ” &&
  “ ((0 : Int) <= cover) ” &&
  “ (cover <= (m + 1)) ” &&
  “ (PartialSpec text tries (j + 1) out_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out_2 (0 : Int))) ∧ ((Znth k out_2 (0 : Int)) <= ((j + 1) * (m + 1))))) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l_2)
  ** (naive_C_Rules.Int64Array.full cnt 26 out_2)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (m = ((@Zlength Int) (tries)))) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j < n)) (PreH11 : (DifferenceReady tries n diff_l)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH13 : (cover = (sum (((@sublist Int) ((0 : Int)) ((j + 1)) (diff_l)))))) (PreH14 : ((0 : Int) <= cover)) (PreH15 : (cover <= (m + 1))) (PreH16 : (PartialSpec text tries j out)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out)) (0 : Int)) <= ((j + 1) * (m + 1))))) ” &&
  “ (PartialSpec text tries (j + 1) ((@replace_Znth Int) (((Znth j text (0 : Int)) - 97)) (((Znth ((Znth j text (0 : Int)) - 97) out (0 : Int)) + cover)) (out))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  intro text tries n m diff_l out j cover H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hp : ∀ i,0≤i ∧ i<Zlength tries → 1≤Znth i tries 0 := by
    intro i hi;exact (H6 i (by omega)).1
  have hc:=H5 j ⟨H9,H10⟩
  have hs:=partial_step text tries diff_l out n j cover H11 ⟨H9,H10⟩ H7 hp hc H13 H16
  have hb:=output_step_bounds out j m (Znth j text 0-97) cover H16.1 (by omega) (by omega) ⟨H14,H15⟩ H17
  exact ⟨hb,hs,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (tries : (List Int)) (s : Int) (n : Int) (p : Int) (m : Int) (cnt : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_l)
  ** (naive_C_Rules.Int64Array.full cnt 26 out)
|--
  EX out_2 : (List Int), EX diff_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib.Spec  text tries out_2) ” &&
  “ (((@Zlength Int) (diff_after)) = (n + 1)) ”
  &&  (naive_C_Rules.CharArray.full s n text)
  ** (naive_C_Rules.IntArray.full p m tries)
  ** (naive_C_Rules.Int64Array.full cnt 26 out_2)
  ** (naive_C_Rules.Int64Array.full ( &( "diff" ) ) (n + 1) diff_after)
) ∨
(
forall (text : (List Int)) (tries : (List Int)) (n : Int) (m : Int) (diff_l : (List Int)) (out : (List Int)) (j : Int) (cover : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> ((1 <= (Znth k tries (0 : Int))) ∧ ((Znth k tries (0 : Int)) < n)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (m = ((@Zlength Int) (tries)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= n)) (PreH12 : (DifferenceReady tries n diff_l)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-m) <= (Znth k diff_l (0 : Int))) ∧ ((Znth k diff_l (0 : Int)) <= (m + 1))))) (PreH14 : (cover = (sum (((@sublist Int) ((0 : Int)) (j) (diff_l)))))) (PreH15 : ((0 : Int) <= cover)) (PreH16 : (cover <= (m + 1))) (PreH17 : (PartialSpec text tries j out)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 26)) -> (((0 : Int) <= (Znth k out (0 : Int))) ∧ ((Znth k out (0 : Int)) <= (j * (m + 1)))))) ,
  TT && emp 
|--
  “ (((@Zlength Int) (diff_l)) = (n + 1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib.Spec  text tries out) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro text tries n m diff_l out j cover H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 state hh
  have he : j=Zlength text := by omega
  rw[he] at H17
  have hp : ∀ i,0≤i ∧ i<Zlength tries → Znth i tries 0<Zlength text := by
    intro i hi;have hp:=H7 i (by omega);omega
  exact ⟨H12.1,partial_complete text tries out hp H17,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_proof_manual
