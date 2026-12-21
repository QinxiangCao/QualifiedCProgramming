import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


private theorem int_bytes (p : Int) :
    naive_C_Rules.undef_store_int p |-- naive_C_Rules.UCharArray.undef_full p 4 := by
  have h:=SimpleC.SL.StoreAux.StoreLibSig.undef_store_integer_as_chars naive_C_Rules.Arch naive_C_Rules.toSeparationLogicSig 4 4 p #v[0,0,0,0] (by decide)
  refine naive_C_Rules.toContext.derivable1_trans _ _ _ h.1 ?_
  change _ |-- (naive_C_Rules.undef_store_uchar (p+0) ** (naive_C_Rules.undef_store_uchar (p+1) ** (naive_C_Rules.undef_store_uchar (p+2) ** (naive_C_Rules.undef_store_uchar (p+3) ** (“ ((4:Int)=4) ” && emp)))))
  simp only[SimpleC.SL.StoreAux.StoreLibSig.store_bytes_as,Int.add_assoc,Int.add_zero]
  entailer!

private theorem bytes_int (p : Int) (ha : aligned_4 p) :
    naive_C_Rules.UCharArray.full p 4 [0,0,0,0] |-- naive_C_Rules.store_int p 0 := by
  refine naive_C_Rules.toContext.derivable1_trans _ _ _ ?_ (naive_C_Rules.store_int_store_char p 0).2
  change (naive_C_Rules.store_uchar (p+0) 0 ** (naive_C_Rules.store_uchar (p+1) 0 ** (naive_C_Rules.store_uchar (p+2) 0 ** (naive_C_Rules.store_uchar (p+3) 0 ** (“ ((4:Int)=4) ” && emp))))) |-- _
  rw[Int.add_zero]
  sep_apply (naive_C_Rules.store_uchar_cast p 0)
  sep_apply (naive_C_Rules.store_uchar_cast (p+1) 0)
  sep_apply (naive_C_Rules.store_uchar_cast (p+2) 0)
  sep_apply (naive_C_Rules.store_uchar_cast (p+3) 0)
  Exists (0:Int) (0:Int) (0:Int) (0:Int)
  have hm : DerivedPredSig.merge_int naive_C_Rules.Endian 0 0 0 0 0 := by rfl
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
      omega
    sep_apply ih (p+4) ha'
    rw[List.replicate_succ]
    rel_rw [naive_C_Rules.IntArray.full_unfold p ((k+1:Nat):Int) (List.replicate k 0) 0]
    have ht':=(naive_C_Rules.IntArray.seg_0_shift p 1 ((k+1:Nat):Int) (List.replicate k 0)).2
    change naive_C_Rules.IntArray.full (p+4) ((k+1:Nat)-1) (List.replicate k 0) |-- _ at ht'
    rw[show ((k+1:Nat):Int)-1=(k:Int) by omega] at ht'
    sep_apply ht'
    change _ ** (p # Int |-> 0) |-- (p # Int |-> 0) ** _
    cancel


private theorem zero_int_array_z (n p : Int) (hn : 0≤n) (ha : aligned_4 p) :
    naive_C_Rules.UCharArray.full p (4*n) (repeat_Z 0 (4*n)) |-- naive_C_Rules.IntArray.full p n (repeat_Z 0 n) := by
  have hs:=zero_int_array n.toNat p ha
  rw[Int.toNat_of_nonneg hn] at hs
  change naive_C_Rules.UCharArray.full p (4*n) (List.replicate (4*n).toNat 0) |-- naive_C_Rules.IntArray.full p n (List.replicate n.toNat 0)
  rw[show (4*n).toNat=4*n.toNat by omega]
  exact hs


open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib
set_option maxHeartbeats 300000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

private theorem repeat_snoc (v n:Int) (hn:0≤n):repeat_Z v (n+1)=repeat_Z v n++[v] := by
  unfold repeat_Z
  rw[show (n+1).toNat=n.toNat+1 by omega,List.replicate_add]
  rfl
private theorem repeat_read (v n i:Int) (hi:0≤i ∧ i< n):Znth i (repeat_Z v n) 0=v := by
  exact Znth_repeat_lt 0 n.toNat i v (by
    change 0≤i ∧ i<(n.toNat:Int)
    rw[Int.toNat_of_nonneg (by omega)]
    exact hi)
private theorem repeat_length (v n:Int) (hn:0≤n):Zlength (repeat_Z v n)=n := by
  change ((List.replicate n.toNat v).length:Int)=n
  rw[List.length_replicate,Int.toNat_of_nonneg hn]
private theorem init_lock (p n:Int):naive_C_Rules.IntArray.undef_full p n
    |-- naive_C_Rules.IntArray.seg p 0 0 [] ** naive_C_Rules.IntArray.undef_seg p 0 n := by
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg p n)
  rel_rw [naive_C_Rules.IntArray.seg_empty p 0 0]
  entailer!
private theorem init_first (p n:Int) (hn:1≤n):naive_C_Rules.IntArray.undef_full p n
    |-- (naive_C_Rules.IntArray.undef_seg p 0 1 ** naive_C_Rules.IntArray.seg p 1 1 []) ** naive_C_Rules.IntArray.undef_seg p 1 n := by
  sep_apply (naive_C_Rules.IntArray.undef_full_split_to_undef_seg p 1 n (by omega))
  rel_rw [naive_C_Rules.IntArray.seg_empty p 1 1]
  entailer!
private theorem clear_tail (p n:Int) (xs:List Int) (hn:0≤n ∧ n≤105):
    naive_C_Rules.IntArray.seg p 0 n xs ** naive_C_Rules.IntArray.undef_seg p n 105
    |-- naive_C_Rules.IntArray.undef_full p 105 := by
  have hm:naive_C_Rules.IntArray.undef_seg p 0 n ** naive_C_Rules.IntArray.undef_seg p n 105
      |-- naive_C_Rules.IntArray.undef_full p 105 := by
    simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using
      (naive_C_Rules.IntArray.undef_seg_merge_to_undef_full p 0 n 105 hn)
  exact naive_C_Rules.toContext.derivable1_trans _ _ _
    (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _
      (naive_C_Rules.IntArray.seg_to_undef_seg p 0 n xs) (fun _ hh=>hh)) hm
private theorem clear_first (p n:Int) (xs:List Int) (hn:1≤n ∧ n≤105):
    naive_C_Rules.IntArray.undef_seg p 0 1 **
      (naive_C_Rules.IntArray.seg p 1 n xs ** naive_C_Rules.IntArray.undef_seg p n 105)
    |-- naive_C_Rules.IntArray.undef_full p 105 := by
  have hm:naive_C_Rules.IntArray.undef_seg p 0 1 ** naive_C_Rules.IntArray.undef_seg p 1 105
      |-- naive_C_Rules.IntArray.undef_full p 105 := by
    simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using
      (naive_C_Rules.IntArray.undef_seg_merge_to_undef_full p 0 1 105 (by omega))
  refine naive_C_Rules.toContext.derivable1_trans _ _ _ ?_ hm
  apply naive_C_Rules.toContext.derivable1_sepcon_mono
  · exact fun _ hh=>hh
  · refine naive_C_Rules.toContext.derivable1_trans _ _ _ ?_
      (naive_C_Rules.IntArray.undef_seg_merge_to_undef_seg p 1 n 105 hn)
    exact naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _
      (naive_C_Rules.IntArray.seg_to_undef_seg p 1 n xs) (fun _ hh=>hh)

private noncomputable def canonical_solver_safety_wit_19 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** ((( &( "c" ) )) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) ”
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** ((( &( "c" ) )) # Int |-> (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))))
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "lock" ) )) # Ptr |-> (lock))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_19 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_safety_wit_19 := by
  change canonical_solver_safety_wit_19
  unfold canonical_solver_safety_wit_19
  left
  intro ins xrows n m k x lock locks dead counts firsts j i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro state hh
  have hb:=(H24.2 (Znth j (Znth i xrows __default) 0) (by omega)).2
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n * m))) -> (((0 : Int) <= (Znth j ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth j ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Zlength Int) ((Znth i xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth i xrows __default))) = (Znth i ins __default))))) ,
  (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.undef_full lock n)
|--
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.seg lock (0 : Int) (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((0 : Int))))
  ** (naive_C_Rules.IntArray.undef_seg lock (0 : Int) n)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n * m))) -> (((0 : Int) <= (Znth j ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth j ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((@Zlength Int) ((Znth i ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Zlength Int) ((Znth i xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth i xrows __default))) = (Znth i ins __default))))) ,
  TT && emp 
|--
  “ (((@repeat_Z Int) ((0 : Int)) ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  left
  intro ins xrows n m k x lock __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hsp :
    (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.undef_full lock n)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.seg lock (0 : Int) (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((0 : Int))))
  ** (naive_C_Rules.IntArray.undef_seg lock (0 : Int) n)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105) := by
    try simp only[Int.sub_zero]
    sep_apply (init_lock lock n)
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  (naive_C_Rules.IntArray.seg lock (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg lock (i + 1) n)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
|--
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.seg lock (0 : Int) (i + 1) ((@repeat_Z Int) ((0 : Int)) ((i + 1))))
  ** (naive_C_Rules.IntArray.undef_seg lock (i + 1) n)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))) = ((@repeat_Z Int) ((0 : Int)) ((i + 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  left
  intro ins xrows n m k x lock i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hsp :
    (naive_C_Rules.IntArray.seg lock (0 : Int) (i + 1) (((@repeat_Z Int) ((0 : Int)) (i)) ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg lock (i + 1) n)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.seg lock (0 : Int) (i + 1) ((@repeat_Z Int) ((0 : Int)) ((i + 1))))
  ** (naive_C_Rules.IntArray.undef_seg lock (i + 1) n)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105) := by
    try simp only[Int.sub_zero]
    rw[repeat_snoc 0 i (by omega)];cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.seg lock (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (naive_C_Rules.IntArray.undef_seg lock i n)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
|--
  EX locks : (List Int), EX dead : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (LockTimesThrough ins locks (0 : Int)) ” &&
  “ (DeadCellsThrough ins locks k (0 : Int) dead) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) ,
  TT && emp 
|--
  “ (DeadCellsThrough ins ((@repeat_Z Int) ((0 : Int)) (i)) k (0 : Int) ((@repeat_Z Int) ((0 : Int)) (105))) ” &&
  “ (LockTimesThrough ins ((@repeat_Z Int) ((0 : Int)) (i)) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  left
  intro ins xrows n m k x lock i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hie:i=n:=by omega
  have hl:=locks_zero ins (repeat_Z 0 n) (by rw[repeat_length 0 n (by omega),←H10])
    (by intro q hq;apply repeat_read;omega)
  have hd:=dead_zero ins (repeat_Z 0 n) (repeat_Z 0 105) k
    (repeat_length 0 105 (by omega)) (repeat_read 0 105 0 (by omega))
    (by intro q hq;apply repeat_read;omega) (by intro q hq;apply repeat_read;omega)
  have hsp :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.seg lock (0 : Int) i ((@repeat_Z Int) ((0 : Int)) (i)))
  ** (naive_C_Rules.IntArray.undef_seg lock i n)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@repeat_Z Int) ((0 : Int)) (105)))
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n ((repeat_Z 0 n)))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((repeat_Z 0 105)))
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105) := by
    try simp only[Int.sub_zero]
    rw[hie]
    rel_rw [naive_C_Rules.IntArray.undef_seg_empty lock n]
    sep_apply (naive_C_Rules.IntArray.seg_to_full lock 0 n (repeat_Z 0 n))
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    entailer!
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (LockTimesThrough ins ((repeat_Z 0 n)) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (DeadCellsThrough ins ((repeat_Z 0 n)) k (0 : Int) ((repeat_Z 0 105))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨(repeat_Z 0 n),(repeat_Z 0 105),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (LockTimesThrough ins locks_2 j) ” &&
  “ (DeadCellsThrough ins locks_2 k j dead_2) ” &&
  “ (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT)))) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.UCharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
|--
  “ (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT)))) ”
  &&  (naive_C_Rules.UCharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  left
  intro ins xrows n m k x lock locks dead j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have haextract :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
    |-- “ aligned_4 (&("writers")) ” := by
    sep_apply (int_array_align (&("writers")) 105 (by omega))
    entailer!
  have ha:=haextract state hh
  change aligned_4 (&("writers")) at ha
  have hsp :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.UCharArray.undef_full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105) := by
    try simp only[Int.sub_zero]
    simp only[Int.zero_mul,Int.add_zero]
    change _ |-- naive_C_Rules.IntArray2.full x n 105 xrows ** naive_C_Rules.IntArray.full lock n locks ** naive_C_Rules.IntArray.full (&("cell_locked")) 105 dead ** naive_C_Rules.UCharArray.undef_full (&("writers")) (4*(k+1)) ** naive_C_Rules.IntArray.undef_seg (&("writers")) (k+1) 105 ** naive_C_Rules.IntArray.undef_full (&("first")) 105
    sep_apply (naive_C_Rules.IntArray.undef_full_split_to_undef_seg (&("writers")) (k+1) 105 (by omega))
    sep_apply (naive_C_Rules.IntArray.undef_seg_to_undef_full (&("writers")) 0 (k+1))
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    have hu:=undef_int_array (k+1).toNat (&("writers"))
    rw[Int.toNat_of_nonneg (by omega)] at hu
    sep_apply hu
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (LockTimesThrough ins (locks) j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (DeadCellsThrough ins (locks) k j (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (retval : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) (PreH18 : (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) ,
  (naive_C_Rules.UCharArray.full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * (k + 1)))))
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (LockTimesThrough ins locks_2 j) ” &&
  “ (DeadCellsThrough ins locks_2 k j dead_2) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (retval : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (retval = (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) (PreH18 : (aligned_4 (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))))) ,
  (naive_C_Rules.UCharArray.full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * (k + 1)))))
|--
  (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  left
  intro ins xrows n m k x lock locks dead j retval __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hsp :
    (naive_C_Rules.UCharArray.full (( &( "writers" ) ) + ((0 : Int) * sizeof(INT))) (sizeof(INT) * (k + 1)) ((@repeat_Z Int) ((0 : Int)) ((sizeof(INT) * (k + 1)))))
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105) := by
    try simp only[Int.sub_zero]
    simp only[Int.zero_mul,Int.add_zero]
    rw[show sizeof(INT)=(4:Int) from rfl]
    sep_apply (zero_int_array_z (k+1) (&("writers")) (by omega) (by simpa only[Int.zero_mul,Int.add_zero] using H18))
    sep_apply (naive_C_Rules.IntArray.full_to_seg (&("writers")) (k+1) (repeat_Z 0 (k+1)))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (LockTimesThrough ins (locks) j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (DeadCellsThrough ins (locks) k j (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) ,
  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (k + 1)) ” &&
  “ (LockTimesThrough ins locks_2 j) ” &&
  “ (DeadCellsThrough ins locks_2 k j dead_2) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 1 ((@repeat_Z Int) ((-1)) ((1 - 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) 1 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 100)) (PreH3 : (Pre k ins)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH9 : (n = ((@Zlength (List Int)) (ins)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH11 : (((@Zlength (List Int)) (xrows)) = n)) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j < m)) (PreH15 : (LockTimesThrough ins locks j)) (PreH16 : (DeadCellsThrough ins locks k j dead)) ,
  (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
|--
  “ (((@repeat_Z Int) ((-1)) ((1 - 1))) = (@List.nil Int)) ”
  &&  (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) 1 105)
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  left
  intro ins xrows n m k x lock locks dead j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hsp :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 1 ((@repeat_Z Int) ((-1)) ((1 - 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) 1 105) := by
    try simp only[Int.sub_zero]
    sep_apply (init_first (&("first")) 105 (by omega))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (1 <= 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (1 <= (k + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (LockTimesThrough ins (locks) j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (DeadCellsThrough ins (locks) k j (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (c + 1) (((@repeat_Z Int) ((-1)) ((c - 1))) ++ ((-1) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (c + 1) 105)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((c + 1) <= (k + 1)) ” &&
  “ (LockTimesThrough ins locks_2 j) ” &&
  “ (DeadCellsThrough ins locks_2 k j dead_2) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (c + 1) ((@repeat_Z Int) ((-1)) (((c + 1) - 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (c + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c <= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) ((c - 1))) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) (((c + 1) - 1)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  left
  intro ins xrows n m k x lock locks dead j c __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hsp :
    (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (c + 1) (((@repeat_Z Int) ((-1)) ((c - 1))) ++ ((-1) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (c + 1) 105)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (c + 1) ((@repeat_Z Int) ((-1)) (((c + 1) - 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (c + 1) 105) := by
    try simp only[Int.sub_zero]
    rw[show c+1-1=(c-1)+1 by omega,repeat_snoc (-1) (c-1) (by omega)]
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (1 <= (c + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : ((c + 1) <= (k + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (LockTimesThrough ins (locks) j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (DeadCellsThrough ins (locks) k j (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Int) ((-1)) ((c - 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) c 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts : (List Int), EX firsts : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (0 : Int)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (0 : Int) k counts) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (LockTimesThrough ins locks j)) (PreH19 : (DeadCellsThrough ins locks k j dead)) ,
  (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Int) ((-1)) ((c - 1))))
|--
  EX firsts : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) (0 : Int)) ” &&
  “ (WriterCounts ins locks (j + 1) (0 : Int) k ((@repeat_Z Int) ((0 : Int)) ((k + 1)))) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  left
  intro ins xrows n m k x lock locks dead j c __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hc:c=k+1:=by omega
  have hs:=direct_initial ins locks j (by omega) H18
  have hd:DeadCellsBefore ins locks k (j+1) dead:=by
    unfold DeadCellsBefore
    rw[before_successor ins locks j (by omega) H18,Int.add_sub_cancel]
    exact H19
  have hw:=counts_initial ins locks (repeat_Z 0 (k+1)) (j+1) k
    (repeat_length 0 (k+1) (by omega)) (by intro q hq;apply repeat_read;omega)
  have hsp :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((@repeat_Z Int) ((0 : Int)) ((k + 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 c ((@repeat_Z Int) ((-1)) ((c - 1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) c 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((repeat_Z 0 (k+1))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) ((repeat_Z (-1) k)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    simp only[hc,Int.add_sub_cancel];cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (DeadCellsBefore ins (locks) k (j + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (DirectLockScan ins (locks) (j + 1) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (WriterCounts ins (locks) (j + 1) (0 : Int) k ((repeat_Z 0 (k+1)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,(repeat_Z 0 (k+1)),(repeat_Z (-1) k),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k) ” &&
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ ((Znth i locks (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) i) ” &&
  “ (WriterCounts ins locks (j + 1) i k counts) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  TT && emp 
|--
  “ (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k) ” &&
  “ (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  left
  intro ins xrows n m k x lock locks dead counts firsts j i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrows:∀r,0≤r ∧ r< n → Zlength (Znth r ins [])=m:=by
    intro r hr
    rw[←Znth_indep ins r __default [] (by rw[←H12];exact hr)]
    exact H13 r hr
  have hxrows:∀r,0≤r ∧ r< n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins []:=by
    intro r hr
    rw[←Znth_indep xrows r __default [] (by rw[H14];exact hr),←Znth_indep ins r __default [] (by rw[←H12];exact hr)]
    exact H15 r hr
  have hcell:Znth j (Znth i xrows __default) 0=Znth j (Znth i ins []) 0:=by
    rw[Znth_indep xrows i __default [] (by rw[H14];omega)]
    exact xrow_cell xrows ins n m i j hxrows (by omega) (by omega)
  have hb:=row_cell_bounds ins n m k i j H12 (by omega) (by omega) hrows H11
  rw[←hcell] at hb
  have hsp :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((Znth i locks (0 : Int)) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : (i <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : (DeadCellsBefore ins locks k (j + 1) dead) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (DirectLockScan ins locks (j + 1) i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (WriterCounts ins locks (j + 1) i k counts) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_10_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) < (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) ((@replace_Znth Int) ((((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1)) (i) (firsts)))
  ** (naive_C_Rules.IntArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (i + 1) k counts_2) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) < (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
|--
  EX counts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks (j + 1) (i + 1) k counts_2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
)

theorem proof_of_solver_entail_wit_10_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_10_1 := by
  change canonical_solver_entail_wit_10_1
  unfold canonical_solver_entail_wit_10_1
  left
  intro ins xrows n m k x lock locks dead counts firsts j i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrows:∀r,0≤r ∧ r< n → Zlength (Znth r ins [])=m:=by
    intro r hr
    rw[←Znth_indep ins r __default [] (by rw[←H15];exact hr)]
    exact H16 r hr
  have hxrows:∀r,0≤r ∧ r< n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins []:=by
    intro r hr
    rw[←Znth_indep xrows r __default [] (by rw[H17];exact hr),←Znth_indep ins r __default [] (by rw[←H15];exact hr)]
    exact H18 r hr
  have hcell:Znth j (Znth i xrows __default) 0=Znth j (Znth i ins []) 0:=by
    rw[Znth_indep xrows i __default [] (by rw[H17];omega)]
    exact xrow_cell xrows ins n m i j hxrows (by omega) (by omega)
  have hib:0≤i ∧ i< Zlength ins:=by omega
  have hlt:0≤i ∧ i< Zlength locks:=by rw[H24.2.1];exact hib
  have hnot:Znth i locks 0≠j+1:=by intro he;have hb:=((H24.2.2 i hib).1.mp he).1;omega
  have hold:Znth i locks 0=Znth i (lock_times_before locks (j+1)) 0:=(H24.2.2 i hib).2 hnot
  have hdead:¬CellWasDead ins (lock_times_before locks (j+1)) j (Znth j (Znth i xrows __default) 0):=by
    simpa only[Int.add_sub_cancel] using dead_false ins locks dead k (j+1) (Znth j (Znth i xrows __default) 0) H23 (by omega) H26
  have hw:WriterAt ins (lock_times_before locks (j+1)) (j+1) (Znth j (Znth i xrows __default) 0) i:=
    ⟨by omega,by omega,by simpa only[Int.add_sub_cancel] using hcell.symm,by simpa only[Int.add_sub_cancel] using hdead⟩
  have hcnew:=counts_step ins locks counts (j+1) i k (Znth j (Znth i xrows __default) 0) (by omega) (by omega) hw H25
  have hsnew:=direct_skip ins locks (j+1) i H24 (by omega) hib (Or.inr (Or.inr (by simpa only[Int.add_sub_cancel,←hcell] using hdead)))
  have hsp :
    (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) ((@replace_Znth Int) ((((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1)) (i) (firsts)))
  ** (naive_C_Rules.IntArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((replace_Znth (Znth j (Znth i xrows __default) 0) (Znth (Znth j (Znth i xrows __default) 0) counts 0+1) counts)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) ((replace_Znth ((Znth j (Znth i xrows __default) 0)-1) i firsts)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    try simp only[Int.sub_zero]
    sep_apply (naive_C_Rules.IntArray.full_to_seg (&("writers")) (k+1) (replace_Znth (Znth j (Znth i xrows __default) 0) (Znth (Znth j (Znth i xrows __default) 0) counts 0+1) counts))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (DeadCellsBefore ins (locks) k (j + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (DirectLockScan ins (locks) (j + 1) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (WriterCounts ins (locks) (j + 1) (i + 1) k ((replace_Znth (Znth j (Znth i xrows __default) 0) (Znth (Znth j (Znth i xrows __default) 0) counts 0+1) counts))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,(replace_Znth (Znth j (Znth i xrows __default) 0) (Znth (Znth j (Znth i xrows __default) 0) counts 0+1) counts),(replace_Znth ((Znth j (Znth i xrows __default) 0)-1) i firsts),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_10_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) >= (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (i + 1) k counts_2) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - 1) firsts (0 : Int)) >= (0 : Int))) (PreH2 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH4 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH6 : (i < n)) (PreH7 : (1 <= k)) (PreH8 : (k <= 100)) (PreH9 : (Pre k ins)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH15 : (n = ((@Zlength (List Int)) (ins)))) (PreH16 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH17 : (((@Zlength (List Int)) (xrows)) = n)) (PreH18 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j < m)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH24 : (DirectLockScan ins locks (j + 1) i)) (PreH25 : (WriterCounts ins locks (j + 1) i k counts)) (PreH26 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
|--
  EX counts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks k (j + 1) dead) ” &&
  “ (DirectLockScan ins locks (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks (j + 1) (i + 1) k counts_2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
)

theorem proof_of_solver_entail_wit_10_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_10_2 := by
  change canonical_solver_entail_wit_10_2
  unfold canonical_solver_entail_wit_10_2
  left
  intro ins xrows n m k x lock locks dead counts firsts j i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrows:∀r,0≤r ∧ r< n → Zlength (Znth r ins [])=m:=by
    intro r hr
    rw[←Znth_indep ins r __default [] (by rw[←H15];exact hr)]
    exact H16 r hr
  have hxrows:∀r,0≤r ∧ r< n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins []:=by
    intro r hr
    rw[←Znth_indep xrows r __default [] (by rw[H17];exact hr),←Znth_indep ins r __default [] (by rw[←H15];exact hr)]
    exact H18 r hr
  have hcell:Znth j (Znth i xrows __default) 0=Znth j (Znth i ins []) 0:=by
    rw[Znth_indep xrows i __default [] (by rw[H17];omega)]
    exact xrow_cell xrows ins n m i j hxrows (by omega) (by omega)
  have hib:0≤i ∧ i< Zlength ins:=by omega
  have hlt:0≤i ∧ i< Zlength locks:=by rw[H24.2.1];exact hib
  have hnot:Znth i locks 0≠j+1:=by intro he;have hb:=((H24.2.2 i hib).1.mp he).1;omega
  have hold:Znth i locks 0=Znth i (lock_times_before locks (j+1)) 0:=(H24.2.2 i hib).2 hnot
  have hdead:¬CellWasDead ins (lock_times_before locks (j+1)) j (Znth j (Znth i xrows __default) 0):=by
    simpa only[Int.add_sub_cancel] using dead_false ins locks dead k (j+1) (Znth j (Znth i xrows __default) 0) H23 (by omega) H26
  have hw:WriterAt ins (lock_times_before locks (j+1)) (j+1) (Znth j (Znth i xrows __default) 0) i:=
    ⟨by omega,by omega,by simpa only[Int.add_sub_cancel] using hcell.symm,by simpa only[Int.add_sub_cancel] using hdead⟩
  have hcnew:=counts_step ins locks counts (j+1) i k (Znth j (Znth i xrows __default) 0) (by omega) (by omega) hw H25
  have hsnew:=direct_skip ins locks (j+1) i H24 (by omega) hib (Or.inr (Or.inr (by simpa only[Int.add_sub_cancel,←hcell] using hdead)))
  have hsp :
    (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.full ( &( "writers" ) ) (k + 1) ((@replace_Znth Int) (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int)))) (((Znth (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) - (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) ((replace_Znth (Znth j (Znth i xrows __default) 0) (Znth (Znth j (Znth i xrows __default) 0) counts 0+1) counts)))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) (firsts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    try simp only[Int.sub_zero]
    sep_apply (naive_C_Rules.IntArray.full_to_seg (&("writers")) (k+1) (replace_Znth (Znth j (Znth i xrows __default) 0) (Znth (Znth j (Znth i xrows __default) 0) counts 0+1) counts))
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (DeadCellsBefore ins (locks) k (j + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (DirectLockScan ins (locks) (j + 1) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (WriterCounts ins (locks) (j + 1) (i + 1) k ((replace_Znth (Znth j (Znth i xrows __default) 0) (Znth (Znth j (Znth i xrows __default) 0) counts 0+1) counts))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,(replace_Znth (Znth j (Znth i xrows __default) 0) (Znth (Znth j (Znth i xrows __default) 0) counts 0+1) counts),firsts,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_10_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH20 : (DirectLockScan ins locks (j + 1) i)) (PreH21 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (i + 1) k counts_2) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH20 : (DirectLockScan ins locks (j + 1) i)) (PreH21 : (WriterCounts ins locks (j + 1) i k counts)) ,
  TT && emp 
|--
  “ (WriterCounts ins locks (j + 1) (i + 1) k counts) ” &&
  “ (DirectLockScan ins locks (j + 1) (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_10_3 := by
  change canonical_solver_entail_wit_10_3
  unfold canonical_solver_entail_wit_10_3
  left
  intro ins xrows n m k x lock locks dead counts firsts j i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrows:∀r,0≤r ∧ r< n → Zlength (Znth r ins [])=m:=by
    intro r hr
    rw[←Znth_indep ins r __default [] (by rw[←H11];exact hr)]
    exact H12 r hr
  have hxrows:∀r,0≤r ∧ r< n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins []:=by
    intro r hr
    rw[←Znth_indep xrows r __default [] (by rw[H13];exact hr),←Znth_indep ins r __default [] (by rw[←H11];exact hr)]
    exact H14 r hr
  have hib:0≤i ∧ i< Zlength ins:=by omega
  have hlt:0≤i ∧ i< Zlength locks:=by rw[H20.2.1];exact hib
  have hnot:Znth i locks 0≠j+1:=by intro he;have hb:=((H20.2.2 i hib).1.mp he).1;omega
  have hold:Znth i locks 0=Znth i (lock_times_before locks (j+1)) 0:=(H20.2.2 i hib).2 hnot
  have hsnew:=direct_skip ins locks (j+1) i H20 (by omega) hib (Or.inl H1)
  have hcnew:=counts_skip ins locks counts (j+1) i k (by omega) (by
    intro q hw
    exact H1 (hold.trans hw.1)
    ) H21
  have hsp :
    (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) (counts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) (firsts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (DeadCellsBefore ins (locks) k (j + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (DirectLockScan ins (locks) (j + 1) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (WriterCounts ins (locks) (j + 1) (i + 1) k (counts)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,counts,firsts,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_10_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (i + 1) k counts_2) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = (0 : Int))) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= n)) (PreH20 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH21 : (DirectLockScan ins locks (j + 1) i)) (PreH22 : (WriterCounts ins locks (j + 1) i k counts)) ,
  TT && emp 
|--
  “ (WriterCounts ins locks (j + 1) (i + 1) k counts) ” &&
  “ (DirectLockScan ins locks (j + 1) (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_10_4 := by
  change canonical_solver_entail_wit_10_4
  unfold canonical_solver_entail_wit_10_4
  left
  intro ins xrows n m k x lock locks dead counts firsts j i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrows:∀r,0≤r ∧ r< n → Zlength (Znth r ins [])=m:=by
    intro r hr
    rw[←Znth_indep ins r __default [] (by rw[←H12];exact hr)]
    exact H13 r hr
  have hxrows:∀r,0≤r ∧ r< n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins []:=by
    intro r hr
    rw[←Znth_indep xrows r __default [] (by rw[H14];exact hr),←Znth_indep ins r __default [] (by rw[←H12];exact hr)]
    exact H15 r hr
  have hcell:Znth j (Znth i xrows __default) 0=Znth j (Znth i ins []) 0:=by
    rw[Znth_indep xrows i __default [] (by rw[H14];omega)]
    exact xrow_cell xrows ins n m i j hxrows (by omega) (by omega)
  have hib:0≤i ∧ i< Zlength ins:=by omega
  have hlt:0≤i ∧ i< Zlength locks:=by rw[H21.2.1];exact hib
  have hnot:Znth i locks 0≠j+1:=by intro he;have hb:=((H21.2.2 i hib).1.mp he).1;omega
  have hold:Znth i locks 0=Znth i (lock_times_before locks (j+1)) 0:=(H21.2.2 i hib).2 hnot
  have hsnew:=direct_skip ins locks (j+1) i H21 (by omega) hib (Or.inr (Or.inl (by simpa only[Int.add_sub_cancel,←hcell] using H1)))
  have hcnew:=counts_skip ins locks counts (j+1) i k (by omega) (by
    intro q hw
    have he:=hw.2.2.1
    simp only[Int.add_sub_cancel] at he
    have hq:q=0:=by rw[←he,←hcell];exact H1
    exact hw.2.1 hq
    ) H22
  have hsp :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) (counts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) (firsts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (DeadCellsBefore ins (locks) k (j + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (DirectLockScan ins (locks) (j + 1) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (WriterCounts ins (locks) (j + 1) (i + 1) k (counts)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,counts,firsts,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_10_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full lock n ((@replace_Znth Int) (i) ((j + 1)) (locks)))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (DeadCellsBefore ins locks_2 k (j + 1) dead_2) ” &&
  “ (DirectLockScan ins locks_2 (j + 1) (i + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) (i + 1) k counts_2) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))))) (PreH2 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) <= k)) (PreH3 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH4 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= k)) (PreH7 : (k <= 100)) (PreH8 : (Pre k ins)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH14 : (n = ((@Zlength (List Int)) (ins)))) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH16 : (((@Zlength (List Int)) (xrows)) = n)) (PreH17 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j < m)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH23 : (DirectLockScan ins locks (j + 1) i)) (PreH24 : (WriterCounts ins locks (j + 1) i k counts)) (PreH25 : ((Znth ((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) dead (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (WriterCounts ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) (j + 1) (i + 1) k counts) ” &&
  “ (DirectLockScan ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) (j + 1) (i + 1)) ” &&
  “ (DeadCellsBefore ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) k (j + 1) dead) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_10_5 := by
  change canonical_solver_entail_wit_10_5
  unfold canonical_solver_entail_wit_10_5
  left
  intro ins xrows n m k x lock locks dead counts firsts j i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrows:∀r,0≤r ∧ r< n → Zlength (Znth r ins [])=m:=by
    intro r hr
    rw[←Znth_indep ins r __default [] (by rw[←H14];exact hr)]
    exact H15 r hr
  have hxrows:∀r,0≤r ∧ r< n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins []:=by
    intro r hr
    rw[←Znth_indep xrows r __default [] (by rw[H16];exact hr),←Znth_indep ins r __default [] (by rw[←H14];exact hr)]
    exact H17 r hr
  have hcell:Znth j (Znth i xrows __default) 0=Znth j (Znth i ins []) 0:=by
    rw[Znth_indep xrows i __default [] (by rw[H16];omega)]
    exact xrow_cell xrows ins n m i j hxrows (by omega) (by omega)
  have hib:0≤i ∧ i< Zlength ins:=by omega
  have hlt:0≤i ∧ i< Zlength locks:=by rw[H23.2.1];exact hib
  have hnot:Znth i locks 0≠j+1:=by intro he;have hb:=((H23.2.2 i hib).1.mp he).1;omega
  have hold:Znth i locks 0=Znth i (lock_times_before locks (j+1)) 0:=(H23.2.2 i hib).2 hnot
  have hdead:CellWasDead ins (lock_times_before locks (j+1)) j (Znth j (Znth i xrows __default) 0):=by
    simpa only[Int.add_sub_cancel] using dead_true ins locks dead k (j+1) (Znth j (Znth i xrows __default) 0) H22 (by omega) H25
  have hdactual:CellWasDead ins (lock_times_before locks (j+1)) ((j+1)-1) (Znth ((j+1)-1) (Znth i ins []) 0):=by
    simpa only[Int.add_sub_cancel,←hcell] using hdead
  have hsnew:=direct_lock ins locks (j+1) i H23 (by omega) hib H4 (by simpa only[Int.add_sub_cancel,←hcell] using H3) hdactual
  have hdnew:=dead_stable ins locks dead k (j+1) i (by omega) hlt (Or.inl H4) H22
  have hcskip:=counts_skip ins locks counts (j+1) i k (by omega) (by
    intro q hw
    have he:=hw.2.2.1
    have hd':CellWasDead ins (lock_times_before locks (j+1)) ((j+1)-1) q:=by rw[←he];exact hdactual
    exact hw.2.2.2 hd') H24
  have hcnew:=counts_stable ins locks counts k (j+1) i (i+1) (by omega) hlt (Or.inl H4) hcskip
  have hsp :
    (naive_C_Rules.IntArray.full lock n ((@replace_Znth Int) (i) ((j + 1)) (locks)))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n ((replace_Znth i (j+1) locks)))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) (counts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) (firsts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (DeadCellsBefore ins ((replace_Znth i (j+1) locks)) k (j + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (DirectLockScan ins ((replace_Znth i (j+1) locks)) (j + 1) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (WriterCounts ins ((replace_Znth i (j+1) locks)) (j + 1) (i + 1) k (counts)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨(replace_Znth i (j+1) locks),dead,counts,firsts,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH19 : (DirectLockScan ins locks (j + 1) i)) (PreH20 : (WriterCounts ins locks (j + 1) i k counts)) ,
  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (k + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) 1 dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) 1 (0 : Int)) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (DeadCellsBefore ins locks k (j + 1) dead)) (PreH19 : (DirectLockScan ins locks (j + 1) i)) (PreH20 : (WriterCounts ins locks (j + 1) i k counts)) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1) 1 (0 : Int)) ” &&
  “ (CellMarksPrefix ins locks counts k (j + 1) 1 dead) ” &&
  “ (WriterCounts ins locks (j + 1) n k counts) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_11 := by
  change canonical_solver_entail_wit_11
  unfold canonical_solver_entail_wit_11
  left
  intro ins xrows n m k x lock locks dead counts firsts j i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrows:∀r,0≤r ∧ r< n → Zlength (Znth r ins [])=m:=by
    intro r hr
    rw[←Znth_indep ins r __default [] (by rw[←H10];exact hr)]
    exact H11 r hr
  have hxrows:∀r,0≤r ∧ r< n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins []:=by
    intro r hr
    rw[←Znth_indep xrows r __default [] (by rw[H12];exact hr),←Znth_indep ins r __default [] (by rw[←H10];exact hr)]
    exact H13 r hr
  have hie:i=Zlength ins:=by omega
  have hsc:DirectLockScan ins locks (j+1) (Zlength ins):=by simpa only[hie] using H19
  have hb:∀q,0≤q ∧ q< Zlength ins → 0≤Znth ((j+1)-1) (Znth q ins []) 0:=by
    intro q hq
    simpa only[Int.add_sub_cancel] using (row_cell_bounds ins n m k q j H10 (by omega) (by omega) hrows H9).1
  obtain ⟨hmarks,hclosure⟩:=scan_complete ins locks counts dead (j+1) k hsc H18 hb
  have hcnew:WriterCounts ins locks (j+1) n k counts:=by
    have he:i=n:=by omega
    simpa only[he] using H20
  have hsp :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) (counts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) (firsts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (1 <= 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (1 <= (k + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (WriterCounts ins (locks) (j + 1) n k (counts)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (CellMarksPrefix ins (locks) (counts) k (j + 1) 1 (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (CollisionClosurePrefix ins (locks) (counts) (j + 1) 1 (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,counts,firsts,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@replace_Znth Int) (c) (1) (dead)))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (2 <= (Znth c counts_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) c (0 : Int)) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) >= 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  TT && emp 
|--
  “ (CellMarksPrefix ins locks counts k (j + 1) (c + 1) ((@replace_Znth Int) (c) (1) (dead))) ” &&
  “ (2 <= (Znth c counts (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_12 := by
  change canonical_solver_entail_wit_12
  unfold canonical_solver_entail_wit_12
  left
  intro ins xrows n m k x lock locks dead counts firsts j c __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hm:=marks_collision ins locks counts dead k (j+1) c (by omega) (by omega) (by omega) H20
  have hsp :
    (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((@replace_Znth Int) (c) (1) (dead)))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 ((replace_Znth c 1 dead)))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) (counts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) (firsts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (1 <= c) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (c <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (2 <= (Znth c (counts) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (WriterCounts ins (locks) (j + 1) n k (counts)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : (CellMarksPrefix ins (locks) (counts) k (j + 1) (c + 1) ((replace_Znth c 1 dead))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : (CollisionClosurePrefix ins (locks) (counts) (j + 1) c (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,(replace_Znth c 1 dead),counts,firsts,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_13_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (naive_C_Rules.IntArray.full lock n ((@replace_Znth Int) (i) ((j + 1)) (locks)))
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (2 <= (Znth c counts_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) c (i + 1)) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) = c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) counts (j + 1) c (i + 1)) ” &&
  “ (CellMarksPrefix ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) counts k (j + 1) (c + 1) dead) ” &&
  “ (WriterCounts ins ((@replace_Znth Int) (i) ((j + 1)) (locks)) (j + 1) n k counts) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_13_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_13_1 := by
  change canonical_solver_entail_wit_13_1
  unfold canonical_solver_entail_wit_13_1
  left
  intro ins xrows n m k x lock locks dead counts firsts j c i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrows:∀r,0≤r ∧ r< n → Zlength (Znth r ins [])=m:=by
    intro r hr
    rw[←Znth_indep ins r __default [] (by rw[←H12];exact hr)]
    exact H13 r hr
  have hxrows:∀r,0≤r ∧ r< n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins []:=by
    intro r hr
    rw[←Znth_indep xrows r __default [] (by rw[H14];exact hr),←Znth_indep ins r __default [] (by rw[←H12];exact hr)]
    exact H15 r hr
  have hcell:Znth j (Znth i xrows __default) 0=Znth j (Znth i ins []) 0:=by
    rw[Znth_indep xrows i __default [] (by rw[H14];omega)]
    exact xrow_cell xrows ins n m i j hxrows (by omega) (by omega)
  have hib:0≤i ∧ i< Zlength ins:=by omega
  have hlt:0≤i ∧ i< Zlength locks:=by rw[H25.2.1];exact hib
  have hnew:=closure_match ins locks counts (j+1) c i (by omega) hib H2
    (by simpa only[Int.add_sub_cancel,←hcell] using H1) (by omega) H20 H25
  have hcnew:=counts_stable ins locks counts k (j+1) i n (by omega) hlt (Or.inl H2) H23
  have hmnew:=marks_stable ins locks counts dead k (j+1) i (c+1) (by omega) hlt (Or.inl H2) H24
  have hsp :
    (naive_C_Rules.IntArray.full lock n ((@replace_Znth Int) (i) ((j + 1)) (locks)))
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n ((replace_Znth i (j+1) locks)))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) (counts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) (firsts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (1 <= c) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (c <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (2 <= (Znth c (counts) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (WriterCounts ins ((replace_Znth i (j+1) locks)) (j + 1) n k (counts)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : (CellMarksPrefix ins ((replace_Znth i (j+1) locks)) (counts) k (j + 1) (c + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : (CollisionClosurePrefix ins ((replace_Znth i (j+1) locks)) (counts) (j + 1) c (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨(replace_Znth i (j+1) locks),dead,counts,firsts,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_13_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts (0 : Int)))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1) n k counts)) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (2 <= (Znth c counts_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) c (i + 1)) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth i locks (0 : Int)) ≠ (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= k)) (PreH19 : (2 <= (Znth c counts (0 : Int)))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : (WriterCounts ins locks (j + 1) n k counts)) (PreH23 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH24 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1) c (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_13_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_13_2 := by
  change canonical_solver_entail_wit_13_2
  unfold canonical_solver_entail_wit_13_2
  left
  intro ins xrows n m k x lock locks dead counts firsts j c i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnew:=closure_skip ins locks counts (j+1) c i (by omega) (Or.inl H1) H24
  have hsp :
    (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) (counts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) (firsts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (1 <= c) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (c <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (2 <= (Znth c (counts) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (WriterCounts ins (locks) (j + 1) n k (counts)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : (CellMarksPrefix ins (locks) (counts) k (j + 1) (c + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : (CollisionClosurePrefix ins (locks) (counts) (j + 1) c (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,counts,firsts,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_13_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= c) ” &&
  “ (c <= k) ” &&
  “ (2 <= (Znth c counts_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) c (i + 1)) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i xrows __default)) ((0 : Int))) ≠ c)) (PreH2 : ((Znth i locks (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (1 <= k)) (PreH5 : (k <= 100)) (PreH6 : (Pre k ins)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH12 : (n = ((@Zlength (List Int)) (ins)))) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH14 : (((@Zlength (List Int)) (xrows)) = n)) (PreH15 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH16 : ((0 : Int) <= j)) (PreH17 : (j < m)) (PreH18 : (1 <= c)) (PreH19 : (c <= k)) (PreH20 : (2 <= (Znth c counts (0 : Int)))) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (WriterCounts ins locks (j + 1) n k counts)) (PreH24 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH25 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1) c (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_13_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_13_3 := by
  change canonical_solver_entail_wit_13_3
  unfold canonical_solver_entail_wit_13_3
  left
  intro ins xrows n m k x lock locks dead counts firsts j c i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrows:∀r,0≤r ∧ r< n → Zlength (Znth r ins [])=m:=by
    intro r hr
    rw[←Znth_indep ins r __default [] (by rw[←H12];exact hr)]
    exact H13 r hr
  have hxrows:∀r,0≤r ∧ r< n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins []:=by
    intro r hr
    rw[←Znth_indep xrows r __default [] (by rw[H14];exact hr),←Znth_indep ins r __default [] (by rw[←H12];exact hr)]
    exact H15 r hr
  have hcell:Znth j (Znth i xrows __default) 0=Znth j (Znth i ins []) 0:=by
    rw[Znth_indep xrows i __default [] (by rw[H14];omega)]
    exact xrow_cell xrows ins n m i j hxrows (by omega) (by omega)
  have hnew:=closure_skip ins locks counts (j+1) c i (by omega) (Or.inr (by simpa only[Int.add_sub_cancel,←hcell] using H1)) H25
  have hsp :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) (counts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) (firsts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (1 <= c) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (c <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (2 <= (Znth c (counts) (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (WriterCounts ins (locks) (j + 1) n k (counts)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : (CellMarksPrefix ins (locks) (counts) k (j + 1) (c + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : (CollisionClosurePrefix ins (locks) (counts) (j + 1) c (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,counts,firsts,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_14 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (WriterCounts ins locks (j + 1) n k counts)) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= m) ” &&
  “ (LockTimesThrough ins locks_2 (j + 1)) ” &&
  “ (DeadCellsThrough ins locks_2 k (j + 1) dead_2) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c > k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= (k + 1))) (PreH18 : (WriterCounts ins locks (j + 1) n k counts)) (PreH19 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH20 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  “ (DeadCellsThrough ins locks k (j + 1) dead) ” &&
  “ (LockTimesThrough ins locks (j + 1)) ”
  &&  (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105)
)

theorem proof_of_solver_entail_wit_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_14 := by
  change canonical_solver_entail_wit_14
  unfold canonical_solver_entail_wit_14
  left
  intro ins xrows n m k x lock locks dead counts firsts j c __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrows:∀r,0≤r ∧ r< n → Zlength (Znth r ins [])=m:=by
    intro r hr
    rw[←Znth_indep ins r __default [] (by rw[←H10];exact hr)]
    exact H11 r hr
  have hxrows:∀r,0≤r ∧ r< n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins []:=by
    intro r hr
    rw[←Znth_indep xrows r __default [] (by rw[H12];exact hr),←Znth_indep ins r __default [] (by rw[←H10];exact hr)]
    exact H13 r hr
  have hl:∀q,0≤q ∧ q< Zlength ins → j+1≤Zlength (Znth q ins []):=by
    intro q hq;rw[hrows q (by omega)];omega
  have hb:∀q,0≤q ∧ q< Zlength ins → 0≤Znth ((j+1)-1) (Znth q ins []) 0 ∧ Znth ((j+1)-1) (Znth q ins []) 0≤k:=by
    intro q hq
    simpa only[Int.add_sub_cancel] using row_cell_bounds ins n m k q j H10 (by omega) (by omega) hrows H9
  have hw:WriterCounts ins locks (j+1) (Zlength ins) k counts:=by simpa only[H10] using H18
  have ht:=cycle_complete ins locks counts (j+1) c k (by omega) (by omega) hl hb hw H20
  have hd:=cycle_dead ins locks counts dead k (j+1) c (by omega) (by omega) hw H19 H20
  have hsp :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.undef_full ( &( "writers" ) ) 105)
  ** (naive_C_Rules.IntArray.undef_full ( &( "first" ) ) 105) := by
    try simp only[Int.sub_zero]
    refine naive_C_Rules.toContext.derivable1_trans _
      ((((naive_C_Rules.IntArray2.full x n 105 xrows ** naive_C_Rules.IntArray.full lock n locks) ** naive_C_Rules.IntArray.full (&("cell_locked")) 105 dead) **
      (naive_C_Rules.IntArray.seg (&("writers")) 0 (k+1) counts ** naive_C_Rules.IntArray.undef_seg (&("writers")) (k+1) 105)) **
      (naive_C_Rules.IntArray.undef_seg (&("first")) 0 1 ** (naive_C_Rules.IntArray.seg (&("first")) 1 (k+1) firsts ** naive_C_Rules.IntArray.undef_seg (&("first")) (k+1) 105))) _ ?_ ?_
    · cancel
    · exact naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _
        (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ (fun _ hh=>hh)
          (clear_tail (&("writers")) (k+1) counts (by omega))) (clear_first (&("first")) (k+1) firsts (by omega))
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : ((j + 1) <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (LockTimesThrough ins (locks) (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (DeadCellsThrough ins (locks) k (j + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_15_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts (0 : Int)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1) n k counts)) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((c + 1) <= (k + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) (c + 1) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j < m)) (PreH16 : (1 <= c)) (PreH17 : (c <= k)) (PreH18 : (2 <= (Znth c counts (0 : Int)))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (WriterCounts ins locks (j + 1) n k counts)) (PreH22 : (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead)) (PreH23 : (CollisionClosurePrefix ins locks counts (j + 1) c i)) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1) (c + 1) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_15_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_15_1 := by
  change canonical_solver_entail_wit_15_1
  unfold canonical_solver_entail_wit_15_1
  left
  intro ins xrows n m k x lock locks dead counts firsts j c i __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hie:i=Zlength ins:=by omega
  have hn:=closure_cell_complete ins locks counts (j+1) c (by simpa only[hie] using H23)
  have hsp :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) (counts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) (firsts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (1 <= (c + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : ((c + 1) <= (k + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (WriterCounts ins (locks) (j + 1) n k (counts)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (CellMarksPrefix ins (locks) (counts) k (j + 1) (c + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (CollisionClosurePrefix ins (locks) (counts) (j + 1) (c + 1) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,counts,firsts,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_15_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (firsts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
|--
  EX locks_2 : (List Int), EX dead_2 : (List Int), EX counts_2 : (List Int), EX firsts_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 100) ” &&
  “ (Pre k ins) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) ” &&
  “ (n = ((@Zlength (List Int)) (ins))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) ” &&
  “ (((@Zlength (List Int)) (xrows)) = n) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < m) ” &&
  “ (1 <= (c + 1)) ” &&
  “ ((c + 1) <= (k + 1)) ” &&
  “ (WriterCounts ins locks_2 (j + 1) n k counts_2) ” &&
  “ (CellMarksPrefix ins locks_2 counts_2 k (j + 1) (c + 1) dead_2) ” &&
  “ (CollisionClosurePrefix ins locks_2 counts_2 (j + 1) (c + 1) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks_2)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead_2)
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (counts : (List Int)) (j : Int) (c : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (c - (0 : Int)) counts (0 : Int)) < 2)) (PreH2 : (c <= k)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100)) (PreH5 : (Pre k ins)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH11 : (n = ((@Zlength (List Int)) (ins)))) (PreH12 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH13 : (((@Zlength (List Int)) (xrows)) = n)) (PreH14 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j < m)) (PreH17 : (1 <= c)) (PreH18 : (c <= (k + 1))) (PreH19 : (WriterCounts ins locks (j + 1) n k counts)) (PreH20 : (CellMarksPrefix ins locks counts k (j + 1) c dead)) (PreH21 : (CollisionClosurePrefix ins locks counts (j + 1) c (0 : Int))) ,
  TT && emp 
|--
  “ (CollisionClosurePrefix ins locks counts (j + 1) (c + 1) (0 : Int)) ” &&
  “ (CellMarksPrefix ins locks counts k (j + 1) (c + 1) dead) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_15_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_entail_wit_15_2 := by
  change canonical_solver_entail_wit_15_2
  unfold canonical_solver_entail_wit_15_2
  left
  intro ins xrows n m k x lock locks dead counts firsts j c __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hm:=marks_no_collision ins locks counts dead k (j+1) c (by omega) H20
  have hn:=closure_no_collision ins locks counts (j+1) c (by omega) H21
  have hsp :
    (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) counts)
  ** (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 dead)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) firsts)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks))
  ** (naive_C_Rules.IntArray.full ( &( "cell_locked" ) ) 105 (dead))
  ** (naive_C_Rules.IntArray.seg ( &( "writers" ) ) (0 : Int) (k + 1) (counts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "writers" ) ) (k + 1) 105)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (0 : Int) 1)
  ** (naive_C_Rules.IntArray.seg ( &( "first" ) ) 1 (k + 1) (firsts))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "first" ) ) (k + 1) 105) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : (1 <= k) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (k <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (Pre k ins) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (m <= 100) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (n = ((@Zlength (List Int)) (ins))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength (List Int)) (xrows)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (j < m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (1 <= (c + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : ((c + 1) <= (k + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (WriterCounts ins (locks) (j + 1) n k (counts)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (CellMarksPrefix ins (locks) (counts) k (j + 1) (c + 1) (dead)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (CollisionClosurePrefix ins (locks) (counts) (j + 1) (c + 1) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,dead,counts,firsts,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (x : Int) (lock : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
|--
  EX out : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib.Spec  k ins out) ” &&
  “ (((@Zlength Int) (out)) = n) ”
  &&  (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n out)
) ∨
(
forall (ins : (List (List Int))) (xrows : (List (List Int))) (n : Int) (m : Int) (k : Int) (locks : (List Int)) (dead : (List Int)) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= m)) (PreH2 : (1 <= k)) (PreH3 : (k <= 100)) (PreH4 : (Pre k ins)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < (n * m))) -> (((0 : Int) <= (Znth q ((@List.flatten Int) (ins)) (0 : Int))) ∧ ((Znth q ((@List.flatten Int) (ins)) (0 : Int)) <= k)))) (PreH10 : (n = ((@Zlength (List Int)) (ins)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((@Zlength Int) ((Znth r ins __default))) = m))) (PreH12 : (((@Zlength (List Int)) (xrows)) = n)) (PreH13 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> ((((@Zlength Int) ((Znth r xrows __default))) = 105) ∧ (((@sublist Int) ((0 : Int)) (m) ((Znth r xrows __default))) = (Znth r ins __default))))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= m)) (PreH16 : (LockTimesThrough ins locks j)) (PreH17 : (DeadCellsThrough ins locks k j dead)) ,
  TT && emp 
|--
  “ (((@Zlength Int) (locks)) = n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib.Spec  k ins locks) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  left
  intro ins xrows n m k x lock locks dead j __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro state hh
  have hrows:∀r,0≤r ∧ r< n → Zlength (Znth r ins [])=m:=by
    intro r hr
    rw[←Znth_indep ins r __default [] (by rw[←H10];exact hr)]
    exact H11 r hr
  have hxrows:∀r,0≤r ∧ r< n → Zlength (Znth r xrows [])=105 ∧ sublist 0 m (Znth r xrows [])=Znth r ins []:=by
    intro r hr
    rw[←Znth_indep xrows r __default [] (by rw[H12];exact hr),←Znth_indep ins r __default [] (by rw[←H10];exact hr)]
    exact H13 r hr
  have he:j=m:=by omega
  have hp:=final_spec ins locks m k (by intro r hr;apply hrows;omega) (by simpa only[he] using H16)
  have hl:Zlength locks=n:=H16.1.trans H10.symm
  have hsp :
    (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n locks)
    |-- (naive_C_Rules.IntArray2.full x n 105 xrows)
  ** (naive_C_Rules.IntArray.full lock n (locks)) := by
    try simp only[Int.sub_zero]
    cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_lib.Spec  k ins (locks)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (((@Zlength Int) ((locks))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Int.zero_mul,Int.add_zero,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  exact ⟨locks,hp0,hp1,hsp state hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P049_411B_multi_core_processor_proof_manual
