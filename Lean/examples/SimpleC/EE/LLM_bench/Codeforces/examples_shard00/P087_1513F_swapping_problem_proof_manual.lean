import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


set_option maxHeartbeats 500000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem int_head (base n:Int) (hn:0<n):intArray.undef_full base n |--
    (base # Int |->_) ** intArray.undef_full (base+4) (n-1):=by
  have hh:intArray.undef_full base n |--
      (base # Int |->_) ** intArray.undef_seg base 1 n:=by
    simpa only[Int.sub_add_cancel,Int.zero_mul,Int.add_zero] using
      (intArray.undef_full_unfold base (n-1) [] (by omega)).1
  sep_apply hh
  sep_apply (intArray.undef_seg_to_undef_full base 1 n)
  change intArray.undef_full (base+1*4) (n-1) ** (base # Int |->_) |-- _
  simp only[Int.one_mul]
  cancel
private theorem int_snoc (base n:Int) (xs:List Int) (x:Int) (hn:0≤n):
    intArray.full base n xs ** ((base+n*4) # Int |-> x)
    |-- intArray.full base (n+1) (xs++[x]):=by
  have hone:((base+n*4) # Int |-> x) |-- intArray.seg base n (n+1) [x]:=
    intArray.seg_single base n x
  sep_apply hone
  sep_apply (intArray.full_to_seg base n xs)
  have hm:intArray.seg base 0 n xs ** intArray.seg base n (n+1) [x]
      |-- intArray.full base (n+1) (xs++[x]):=by
    simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using
      (intArray.seg_merge_to_full base 0 n (n+1) xs [x] (by omega))
  exact hm
private theorem undef_nonneg
    (base n:Int):SegArray.undef_full base n |-- “0≤n”:=by
  intro st hh
  change 0≤n
  by_contra hn
  have he:n.toNat=0:=by omega
  change naive_C_Rules.store_undef_array_rec undef_segment base 0 n n.toNat st at hh
  rw[he] at hh
  have hz:0=n:=hh.1
  omega

private noncomputable def canonical_overlap_safety_wit_26 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> ((Znth (lo - 1) «prefix» (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> ((Znth (lo - 1) «prefix» (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
)


theorem proof_of_overlap_safety_wit_26 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_safety_wit_26 := by
  change canonical_overlap_safety_wit_26
  unfold canonical_overlap_safety_wit_26
  left
  intro left right a na b nb sorted «prefix» i lo hi best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth i left __default=Znth i left (0,0):=Znth_indep left i __default (0,0) (by omega)
  have hleft:=bounded_nth left i __default H17 (by omega)
  have hpref:=prefix_value_bounds sorted «prefix» nb (lo-1) H15 H19 H21 (by omega)
  have hp0 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : ((INT_MIN) <= ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)

private noncomputable def canonical_overlap_safety_wit_27 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo = hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH24 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** ((( &( "x" ) )) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** ((( &( "pref" ) )) # Ptr |-> (pref))
|--
  “ ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
)


theorem proof_of_overlap_safety_wit_27 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_safety_wit_27 := by
  change canonical_overlap_safety_wit_27
  unfold canonical_overlap_safety_wit_27
  left
  intro left right a na b nb sorted «prefix» i lo hi best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth i left __default=Znth i left (0,0):=Znth_indep left i __default (0,0) (by omega)
  have hleft:=bounded_nth left i __default H17 (by omega)
  have hpref:=prefix_value_bounds sorted «prefix» nb (lo-1) H15 H19 H21 (by omega)
  have hp0 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : ((INT_MIN) <= (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)

private noncomputable def canonical_overlap_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH3 : (Permutation right sorted)) (PreH4 : (SegmentsBounded sorted)) (PreH5 : (SegmentsSortedByLeft sorted)) (PreH6 : (nb ≠ (0 : Int))) (PreH7 : (na ≠ (0 : Int))) (PreH8 : (na = ((@Zlength (Int × Int)) (left)))) (PreH9 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH10 : ((0 : Int) <= na)) (PreH11 : (na <= 200000)) (PreH12 : ((0 : Int) <= nb)) (PreH13 : (nb <= 200000)) (PreH14 : (SegmentsBounded left)) (PreH15 : (SegmentsBounded right)) ,
  (intArray.undef_full retval nb)
  ** (SegArray.full b nb sorted)
  ** (SegArray.full a na left)
|--
  EX sorted_2 : (List (Int × Int)), EX «prefix» : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nb) ” &&
  “ (((@Zlength Int) («prefix»)) = (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» (0 : Int)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full retval (0 : Int) «prefix»)
  ** (intArray.undef_full (retval + ((0 : Int) * sizeof(INT))) (nb - (0 : Int)))
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH3 : (Permutation right sorted)) (PreH4 : (SegmentsBounded sorted)) (PreH5 : (SegmentsSortedByLeft sorted)) (PreH6 : (nb ≠ (0 : Int))) (PreH7 : (na ≠ (0 : Int))) (PreH8 : (na = ((@Zlength (Int × Int)) (left)))) (PreH9 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH10 : ((0 : Int) <= na)) (PreH11 : (na <= 200000)) (PreH12 : ((0 : Int) <= nb)) (PreH13 : (nb <= 200000)) (PreH14 : (SegmentsBounded left)) (PreH15 : (SegmentsBounded right)) ,
  (intArray.undef_full retval nb)
  ** (SegArray.full b nb sorted)
  ** (SegArray.full a na left)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nb) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 (@List.nil Int) (0 : Int)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.undef_full (retval + ((0 : Int) * sizeof(INT))) (nb - (0 : Int)))
)


theorem proof_of_overlap_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_1 := by
  change canonical_overlap_entail_wit_1
  unfold canonical_overlap_entail_wit_1
  left
  intro left right a na b nb sorted retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hpref:=prefix_nil sorted
  have hsp:
    (intArray.undef_full retval nb)
  ** (SegArray.full b nb sorted)
  ** (SegArray.full a na left)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full retval (0 : Int) (([])))
  ** (intArray.undef_full (retval + ((0 : Int) * (4 : Int))) (nb - (0 : Int))) := by
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    cancel
    exact fun st h=>(intArray.full_empty retval 0).2 st ⟨rfl,h⟩
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((0 : Int) <= nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : (((@Zlength Int) ((([])))) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (PrefixRightMaxima (sorted) (([])) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,([]),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nb)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref i «prefix»)
  ** (intArray.undef_full (pref + (i * sizeof(INT))) (nb - i))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = i) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 i) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted_2)))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted_2 __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted_2 __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted_2)))
  ** (intArray.full pref i prefix_2)
  ** (((pref + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < nb)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.undef_full (pref + (i * sizeof(INT))) (nb - i))
|--
  EX sorted_2 : (List (Int × Int)), EX x : Int,
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < nb) ” &&
  “ (((@Zlength Int) («prefix»)) = i) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» i) ”
  &&  (((pref + (i * sizeof(INT)))) # Int |-> (x))
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted_2)))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted_2 __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted_2 __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted_2)))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
)


theorem proof_of_overlap_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_2 := by
  change canonical_overlap_entail_wit_2
  unfold canonical_overlap_entail_wit_2
  left
  intro left right a na b nb sorted «prefix» i pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hsp:
    (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref i «prefix»)
  ** (intArray.undef_full (pref + (i * (4 : Int))) (nb - i))
    |-- (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) ((sorted))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i (sorted) __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i (sorted) __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) ((sorted))))
  ** (intArray.full pref i («prefix»))
  ** (((pref + (i * (4 : Int)))) # Int |->_)
  ** (intArray.undef_full (pref + ((i + 1) * (4 : Int))) ((nb - i) - 1)) := by
    sep_apply (segment_full_split b nb (i) sorted __default H11 (by omega))
    dsimp only[store_segment]
    sep_apply (int_head (pref+i*4) (nb-i) (by omega))
    have he:pref+i*4+4=pref+(i+1)*4:=by omega
    simp only[he]
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : (i < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : (((@Zlength Int) ((«prefix»))) = i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (PrefixRightMaxima (sorted) («prefix») i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) > ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Int) («prefix»)) = i)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left)) (PreH14 : (Permutation right sorted)) (PreH15 : (SegmentsBounded sorted)) (PreH16 : (SegmentsSortedByLeft sorted)) (PreH17 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * sizeof(INT)))) # Int |-> ((Znth (i - 1) «prefix» (0 : Int))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) <= INT_MAX)) (PreH2 : (((@Prod.snd Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH3 : (((@Prod.fst Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH4 : ((Znth (i - 1) «prefix» (0 : Int)) >= INT_MIN)) (PreH5 : (((@Prod.snd Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH6 : (((@Prod.fst Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH7 : ((Znth (i - 1) «prefix» (0 : Int)) > ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH8 : (i ≠ (0 : Int))) (PreH9 : (na = ((@Zlength (Int × Int)) (left)))) (PreH10 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH11 : ((0 : Int) < na)) (PreH12 : (na <= 200000)) (PreH13 : ((0 : Int) < nb)) (PreH14 : (nb <= 200000)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < nb)) (PreH17 : (((@Zlength Int) («prefix»)) = i)) (PreH18 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH19 : (SegmentsBounded left)) (PreH20 : (Permutation right sorted)) (PreH21 : (SegmentsBounded sorted)) (PreH22 : (SegmentsSortedByLeft sorted)) (PreH23 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * sizeof(INT)))) # Int |-> ((Znth (i - 1) «prefix» (0 : Int))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
)


theorem proof_of_overlap_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_3_1 := by
  change canonical_overlap_entail_wit_3_1
  unfold canonical_overlap_entail_wit_3_1
  left
  intro left right a na b nb sorted «prefix» i pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth i sorted __default=Znth i sorted (0,0):=Znth_indep sorted i __default (0,0) (by omega)
  have hpref:=prefix_snoc sorted «prefix» i (Znth (i-1) «prefix» 0) H17 (by omega)
    (by right;constructor;omega;rfl) (by rw[←hnth] <;> omega) (by intro hi;omega)
  have hplen:=hpref.1
  have hsp:
    (intArray.full pref i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * (4 : Int)))) # Int |-> ((Znth (i - 1) «prefix» (0 : Int))))
  ** (intArray.undef_full (pref + ((i + 1) * (4 : Int))) ((nb - i) - 1))
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref (i + 1) ((«prefix»++[Znth (i-1) «prefix» 0])))
  ** (intArray.undef_full (pref + ((i + 1) * (4 : Int))) (nb - (i + 1))) := by
    have hm_b:=segment_full_merge b nb (i) sorted __default (by omega) (by omega)
    dsimp only[store_segment] at hm_b
    sep_apply hm_b
    sep_apply (int_snoc pref i «prefix» (Znth (i-1) «prefix» 0) (by omega))
    simp only[show nb-(i+1)=nb-i-1 from by omega]
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((i + 1) <= nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : (((@Zlength Int) (((«prefix»++[Znth (i-1) «prefix» 0])))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (PrefixRightMaxima (sorted) ((«prefix»++[Znth (i-1) «prefix» 0])) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,(«prefix»++[Znth (i-1) «prefix» 0]),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i = (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (intArray.full pref i «prefix»)
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH5 : (i = (0 : Int))) (PreH6 : (na = ((@Zlength (Int × Int)) (left)))) (PreH7 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH8 : ((0 : Int) < na)) (PreH9 : (na <= 200000)) (PreH10 : ((0 : Int) < nb)) (PreH11 : (nb <= 200000)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < nb)) (PreH14 : (((@Zlength Int) («prefix»)) = i)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (SegmentsBounded left)) (PreH17 : (Permutation right sorted)) (PreH18 : (SegmentsBounded sorted)) (PreH19 : (SegmentsSortedByLeft sorted)) (PreH20 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (intArray.full pref i «prefix»)
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
)


theorem proof_of_overlap_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_3_2 := by
  change canonical_overlap_entail_wit_3_2
  unfold canonical_overlap_entail_wit_3_2
  left
  intro left right a na b nb sorted «prefix» i pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth i sorted __default=Znth i sorted (0,0):=Znth_indep sorted i __default (0,0) (by omega)
  have hpref:=prefix_snoc sorted «prefix» i ((Znth i sorted __default).2) H16 (by omega)
    (by left;rw[hnth]) (by rw[←hnth] <;> omega) (by intro hi;omega)
  have hplen:=hpref.1
  have hsp:
    (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (intArray.full pref i «prefix»)
  ** (((pref + (i * (4 : Int)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * (4 : Int))) ((nb - i) - 1))
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref (i + 1) ((«prefix»++[(Znth i sorted __default).2])))
  ** (intArray.undef_full (pref + ((i + 1) * (4 : Int))) (nb - (i + 1))) := by
    have hm_b:=segment_full_merge b nb (i) sorted __default (by omega) (by omega)
    dsimp only[store_segment] at hm_b
    sep_apply hm_b
    sep_apply (int_snoc pref i «prefix» ((Znth i sorted __default).2) (by omega))
    simp only[show nb-(i+1)=nb-i-1 from by omega]
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((i + 1) <= nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : (((@Zlength Int) (((«prefix»++[(Znth i sorted __default).2])))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (PrefixRightMaxima (sorted) ((«prefix»++[(Znth i sorted __default).2])) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,(«prefix»++[(Znth i sorted __default).2]),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_3_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (i - 1) «prefix» (0 : Int)) <= ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < nb)) (PreH11 : (((@Zlength Int) («prefix»)) = i)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (SegmentsBounded left)) (PreH14 : (Permutation right sorted)) (PreH15 : (SegmentsBounded sorted)) (PreH16 : (SegmentsSortedByLeft sorted)) (PreH17 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i sorted __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i sorted __default))) >= INT_MIN)) (PreH5 : ((Znth (i - 1) «prefix» (0 : Int)) <= ((@Prod.snd Int Int) ((Znth i sorted __default))))) (PreH6 : (i ≠ (0 : Int))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) < na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) < nb)) (PreH12 : (nb <= 200000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < nb)) (PreH15 : (((@Zlength Int) («prefix»)) = i)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» i)) ,
  (intArray.full pref i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * sizeof(INT)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) ((nb - i) - 1))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 (i + 1)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref (i + 1) prefix_2)
  ** (intArray.undef_full (pref + ((i + 1) * sizeof(INT))) (nb - (i + 1)))
)


theorem proof_of_overlap_entail_wit_3_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_3_3 := by
  change canonical_overlap_entail_wit_3_3
  unfold canonical_overlap_entail_wit_3_3
  left
  intro left right a na b nb sorted «prefix» i pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth i sorted __default=Znth i sorted (0,0):=Znth_indep sorted i __default (0,0) (by omega)
  have hpref:=prefix_snoc sorted «prefix» i ((Znth i sorted __default).2) H17 (by omega)
    (by left;rw[hnth]) (by rw[←hnth] <;> omega) (by intro hi;omega)
  have hplen:=hpref.1
  have hsp:
    (intArray.full pref i «prefix»)
  ** (SegArray.full a na left)
  ** (SegArray.full b i ((@sublist (Int × Int)) ((0 : Int)) (i) (sorted)))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i sorted __default)))))
  ** ((&(((b + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (SegArray.full (b + ((i + 1) * sizeof("Seg"))) ((nb - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (nb) (sorted)))
  ** (((pref + (i * (4 : Int)))) # Int |-> (((@Prod.snd Int Int) ((Znth i sorted __default)))))
  ** (intArray.undef_full (pref + ((i + 1) * (4 : Int))) ((nb - i) - 1))
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref (i + 1) ((«prefix»++[(Znth i sorted __default).2])))
  ** (intArray.undef_full (pref + ((i + 1) * (4 : Int))) (nb - (i + 1))) := by
    have hm_b:=segment_full_merge b nb (i) sorted __default (by omega) (by omega)
    dsimp only[store_segment] at hm_b
    sep_apply hm_b
    sep_apply (int_snoc pref i «prefix» ((Znth i sorted __default).2) (by omega))
    simp only[show nb-(i+1)=nb-i-1 from by omega]
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((i + 1) <= nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : (((@Zlength Int) (((«prefix»++[(Znth i sorted __default).2])))) = (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (PrefixRightMaxima (sorted) ((«prefix»++[(Znth i sorted __default).2])) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,(«prefix»++[(Znth i sorted __default).2]),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (PreH1 : (i >= nb)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref i «prefix»)
  ** (intArray.undef_full (pref + (i * sizeof(INT))) (nb - i))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= na) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (0 : Int) (0 : Int)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (pref : Int) ,
forall (PreH1 : (i >= nb)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= nb)) (PreH10 : (((@Zlength Int) («prefix»)) = i)) (PreH11 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH12 : (SegmentsBounded left)) (PreH13 : (Permutation right sorted)) (PreH14 : (SegmentsBounded sorted)) (PreH15 : (SegmentsSortedByLeft sorted)) (PreH16 : (PrefixRightMaxima sorted «prefix» i)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref i «prefix»)
  ** (intArray.undef_full (pref + (i * sizeof(INT))) (nb - i))
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= na) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (0 : Int) (0 : Int)) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
)


theorem proof_of_overlap_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_4 := by
  change canonical_overlap_entail_wit_4
  unfold canonical_overlap_entail_wit_4
  left
  intro left right a na b nb sorted «prefix» i pref H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hie:i=nb:=by omega
  have hd:=directed_zero left right
  have hpref:PrefixRightMaxima sorted «prefix» nb:=by simpa only[hie] using H16
  have hsp:
    (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref i «prefix»)
  ** (intArray.undef_full (pref + (i * (4 : Int))) (nb - i))
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref nb («prefix»)) := by
    simp only[hie,Int.sub_self]
    sep_apply (intArray.undef_full_empty (pref+nb*4)).1
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((0 : Int) <= na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : ((0 : Int) <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (((@Zlength Int) ((«prefix»))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (PrefixRightMaxima (sorted) («prefix») nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (DirectedOverlapMaximumPrefix left right (0 : Int) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nb) ” &&
  “ (nb <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) (0 : Int) nb) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  TT && emp 
|--
  “ (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) (0 : Int) nb) ”
  &&  emp
)


theorem proof_of_overlap_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_5 := by
  change canonical_overlap_entail_wit_5
  unfold canonical_overlap_entail_wit_5
  left
  intro left right a na b nb sorted «prefix» i best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hbracket:UpperBoundBracket sorted (Znth i left __default).1 0 nb:=by
    rw[←H12];exact bracket_initial sorted _
  have hsp:
    (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref nb («prefix»)) := by
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : (i < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : ((0 : Int) <= nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (nb <= nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : ((0 : Int) <= best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (best <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (((@Zlength Int) ((«prefix»))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp18 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp19 : (PrefixRightMaxima (sorted) («prefix») nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp20 : (DirectedOverlapMaximumPrefix left right i best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp21 : (UpperBoundBracket (sorted) ((@Prod.fst Int Int) ((Znth i left __default))) (0 : Int) nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) ”
  &&  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b (Z.quot (lo + hi) 2) ((@sublist (Int × Int)) ((0 : Int)) ((Z.quot (lo + hi) 2)) (sorted_2)))
  ** ((&(((b + ((Z.quot (lo + hi) 2) * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth (Z.quot (lo + hi) 2) sorted_2 __default)))))
  ** ((&(((b + ((Z.quot (lo + hi) 2) * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth (Z.quot (lo + hi) 2) sorted_2 __default)))))
  ** (SegArray.full (b + (((Z.quot (lo + hi) 2) + 1) * sizeof("Seg"))) ((nb - (Z.quot (lo + hi) 2)) - 1) ((@sublist (Int × Int)) (((Z.quot (lo + hi) 2) + 1)) (nb) (sorted_2)))
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) ”
  &&  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b (Z.quot (lo + hi) 2) ((@sublist (Int × Int)) ((0 : Int)) ((Z.quot (lo + hi) 2)) (sorted_2)))
  ** ((&(((b + ((Z.quot (lo + hi) 2) * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth (Z.quot (lo + hi) 2) sorted_2 __default)))))
  ** ((&(((b + ((Z.quot (lo + hi) 2) * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth (Z.quot (lo + hi) 2) sorted_2 __default)))))
  ** (SegArray.full (b + (((Z.quot (lo + hi) 2) + 1) * sizeof("Seg"))) ((nb - (Z.quot (lo + hi) 2)) - 1) ((@sublist (Int × Int)) (((Z.quot (lo + hi) 2) + 1)) (nb) (sorted_2)))
)


theorem proof_of_overlap_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_6 := by
  change canonical_overlap_entail_wit_6
  unfold canonical_overlap_entail_wit_6
  left
  intro left right a na b nb sorted «prefix» i lo hi best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hquot:Z.quot (lo+hi) 2=(lo+hi)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmid:lo≤Z.quot (lo+hi) 2 ∧ Z.quot (lo+hi) 2<hi:=by rw[hquot];omega
  have hsp:
    (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
    |-- (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b (Z.quot (lo + hi) 2) ((@sublist (Int × Int)) ((0 : Int)) ((Z.quot (lo + hi) 2)) ((sorted))))
  ** ((&(((b + ((Z.quot (lo + hi) 2) * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth (Z.quot (lo + hi) 2) (sorted) __default)))))
  ** ((&(((b + ((Z.quot (lo + hi) 2) * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth (Z.quot (lo + hi) 2) (sorted) __default)))))
  ** (SegArray.full (b + (((Z.quot (lo + hi) 2) + 1) * sizeof("Seg"))) ((nb - (Z.quot (lo + hi) 2)) - 1) ((@sublist (Int × Int)) (((Z.quot (lo + hi) 2) + 1)) (nb) ((sorted))))
  ** (intArray.full pref nb («prefix»)) := by
    sep_apply (segment_full_split a na (i) left __default H2.symm (by omega))
    dsimp only[store_segment]
    sep_apply (segment_full_split b nb (Z.quot (lo+hi) 2) sorted __default H15 (by omega))
    dsimp only[store_segment]
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : (i < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (lo <= (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : ((Z.quot (lo + hi) 2) < hi) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (hi <= nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : ((0 : Int) <= best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (best <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (((@Zlength Int) ((«prefix»))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp18 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp19 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp20 : (PrefixRightMaxima (sorted) («prefix») nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp21 : (DirectedOverlapMaximumPrefix left right i best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp22 : (UpperBoundBracket (sorted) ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_7_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (md : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.fst Int Int) ((Znth md sorted __default))) <= ((@Prod.fst Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= md)) (PreH12 : (md < hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof("Seg"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= (md + 1)) ” &&
  “ ((md + 1) <= hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) (md + 1) hi) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (md : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth md sorted __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth md sorted __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH5 : (((@Prod.snd Int Int) ((Znth md sorted __default))) >= INT_MIN)) (PreH6 : (((@Prod.fst Int Int) ((Znth md sorted __default))) >= INT_MIN)) (PreH7 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH8 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH9 : (((@Prod.fst Int Int) ((Znth md sorted __default))) <= ((@Prod.fst Int Int) ((Znth i left __default))))) (PreH10 : (na = ((@Zlength (Int × Int)) (left)))) (PreH11 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH12 : ((0 : Int) < na)) (PreH13 : (na <= 200000)) (PreH14 : ((0 : Int) < nb)) (PreH15 : (nb <= 200000)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < na)) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= md)) (PreH20 : (md < hi)) (PreH21 : (hi <= nb)) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH25 : (((@Zlength Int) («prefix»)) = nb)) (PreH26 : (SegmentsBounded left)) (PreH27 : (Permutation right sorted)) (PreH28 : (SegmentsBounded sorted)) (PreH29 : (SegmentsSortedByLeft sorted)) (PreH30 : (PrefixRightMaxima sorted «prefix» nb)) (PreH31 : (DirectedOverlapMaximumPrefix left right i best)) (PreH32 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof("Seg"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= (md + 1)) ” &&
  “ ((md + 1) <= hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) (md + 1) hi) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)


theorem proof_of_overlap_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_7_1 := by
  change canonical_overlap_entail_wit_7_1
  unfold canonical_overlap_entail_wit_7_1
  left
  intro left right a na b nb sorted «prefix» i lo md hi best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth md sorted __default=Znth md sorted (0,0):=Znth_indep sorted md __default (0,0) (by omega)
  have hb:=bracket_lo sorted (Znth i left __default).1 lo hi md H21 H24 (by omega) (by rw[←hnth] <;> omega)
  have hsp:
    (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof("Seg"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
  ** (intArray.full pref nb «prefix»)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref nb («prefix»)) := by
    have hm_a:=segment_full_merge a na (i) left __default H2.symm (by omega)
    dsimp only[store_segment] at hm_a
    sep_apply hm_a
    have hm_b:=segment_full_merge b nb (md) sorted __default H16 (by omega)
    dsimp only[store_segment] at hm_b
    sep_apply hm_b
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : (i < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= (md + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : ((md + 1) <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (hi <= nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : ((0 : Int) <= best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (best <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (((@Zlength Int) ((«prefix»))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp18 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp19 : (PrefixRightMaxima (sorted) («prefix») nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp20 : (DirectedOverlapMaximumPrefix left right i best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp21 : (UpperBoundBracket (sorted) ((@Prod.fst Int Int) ((Znth i left __default))) (md + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_7_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (md : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.fst Int Int) ((Znth md sorted __default))) > ((@Prod.fst Int Int) ((Znth i left __default))))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= md)) (PreH12 : (md < hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof("Seg"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= md) ” &&
  “ (md <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo md) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (md : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth md sorted __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth md sorted __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH5 : (((@Prod.snd Int Int) ((Znth md sorted __default))) >= INT_MIN)) (PreH6 : (((@Prod.fst Int Int) ((Znth md sorted __default))) >= INT_MIN)) (PreH7 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH8 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH9 : (((@Prod.fst Int Int) ((Znth md sorted __default))) > ((@Prod.fst Int Int) ((Znth i left __default))))) (PreH10 : (na = ((@Zlength (Int × Int)) (left)))) (PreH11 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH12 : ((0 : Int) < na)) (PreH13 : (na <= 200000)) (PreH14 : ((0 : Int) < nb)) (PreH15 : (nb <= 200000)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < na)) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= md)) (PreH20 : (md < hi)) (PreH21 : (hi <= nb)) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH25 : (((@Zlength Int) («prefix»)) = nb)) (PreH26 : (SegmentsBounded left)) (PreH27 : (Permutation right sorted)) (PreH28 : (SegmentsBounded sorted)) (PreH29 : (SegmentsSortedByLeft sorted)) (PreH30 : (PrefixRightMaxima sorted «prefix» nb)) (PreH31 : (DirectedOverlapMaximumPrefix left right i best)) (PreH32 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof("Seg"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= md) ” &&
  “ (md <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo md) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)


theorem proof_of_overlap_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_7_2 := by
  change canonical_overlap_entail_wit_7_2
  unfold canonical_overlap_entail_wit_7_2
  left
  intro left right a na b nb sorted «prefix» i lo md hi best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth md sorted __default=Znth md sorted (0,0):=Znth_indep sorted md __default (0,0) (by omega)
  have hb:=bracket_hi sorted (Znth i left __default).1 lo hi md H21 H24 (by omega) (by rw[←hnth] <;> omega)
  have hsp:
    (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b md ((@sublist (Int × Int)) ((0 : Int)) (md) (sorted)))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth md sorted __default)))))
  ** ((&(((b + (md * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth md sorted __default)))))
  ** (SegArray.full (b + ((md + 1) * sizeof("Seg"))) ((nb - md) - 1) ((@sublist (Int × Int)) ((md + 1)) (nb) (sorted)))
  ** (intArray.full pref nb «prefix»)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref nb («prefix»)) := by
    have hm_a:=segment_full_merge a na (i) left __default H2.symm (by omega)
    dsimp only[store_segment] at hm_a
    sep_apply hm_a
    have hm_b:=segment_full_merge b nb (md) sorted __default H16 (by omega)
    dsimp only[store_segment] at hm_b
    sep_apply hm_b
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : (i < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (lo <= md) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (md <= nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : ((0 : Int) <= best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (best <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (((@Zlength Int) ((«prefix»))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp18 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp19 : (PrefixRightMaxima (sorted) («prefix») nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp20 : (DirectedOverlapMaximumPrefix left right i best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp21 : (UpperBoundBracket (sorted) ((@Prod.fst Int Int) ((Znth i left __default))) lo md) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (lo >= hi)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo = hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) ”
  &&  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (lo >= hi)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < na)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= nb)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 1000000000)) (PreH15 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH16 : (((@Zlength Int) («prefix»)) = nb)) (PreH17 : (SegmentsBounded left)) (PreH18 : (Permutation right sorted)) (PreH19 : (SegmentsBounded sorted)) (PreH20 : (SegmentsSortedByLeft sorted)) (PreH21 : (PrefixRightMaxima sorted «prefix» nb)) (PreH22 : (DirectedOverlapMaximumPrefix left right i best)) (PreH23 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < na) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo = hi) ” &&
  “ (hi <= nb) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right i best) ” &&
  “ (UpperBoundBracket sorted_2 ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) ”
  &&  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted_2)
)


theorem proof_of_overlap_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_8 := by
  change canonical_overlap_entail_wit_8
  unfold canonical_overlap_entail_wit_8
  left
  intro left right a na b nb sorted «prefix» i lo hi best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hsp:
    (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
    |-- (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref nb («prefix»)) := by
    sep_apply (segment_full_split a na (i) left __default (by omega) (by omega))
    dsimp only[store_segment]
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : (i < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (lo = hi) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (hi <= nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : ((0 : Int) <= best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (best <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (((@Zlength Int) ((«prefix»))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp18 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp19 : (PrefixRightMaxima (sorted) («prefix») nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp20 : (DirectedOverlapMaximumPrefix left right i best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp21 : (UpperBoundBracket (sorted) ((@Prod.fst Int Int) ((Znth i left __default))) lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_9_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ” &&
  “ (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH5 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH6 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) < na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) < nb)) (PreH12 : (nb <= 200000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < na)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH21 : (((@Zlength Int) («prefix»)) = nb)) (PreH22 : (SegmentsBounded left)) (PreH23 : (Permutation right sorted)) (PreH24 : (SegmentsBounded sorted)) (PreH25 : (SegmentsSortedByLeft sorted)) (PreH26 : (PrefixRightMaxima sorted «prefix» nb)) (PreH27 : (DirectedOverlapMaximumPrefix left right i best)) (PreH28 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH29 : (lo ≠ (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ” &&
  “ (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)


theorem proof_of_overlap_entail_wit_9_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_9_1 := by
  change canonical_overlap_entail_wit_9_1
  unfold canonical_overlap_entail_wit_9_1
  left
  intro left right a na b nb sorted «prefix» i lo hi best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth i left __default=Znth i left (0,0):=Znth_indep left i __default (0,0) (by omega)
  have hleft:=bounded_nth left i __default H18 (by omega)
  have hbracket:UpperBoundBracket sorted (Znth i left (0,0)).1 lo lo:=by
    simpa only[hnth,show hi=lo from by omega] using H24
  have hhnext:=directed_scan_step left right sorted «prefix» nb i lo best H19 H22 hbracket (by omega) (by omega) (by omega) H23
  have hcalc:max best (max 0 (min (Znth i left (0,0)).2 (Znth (lo-1) «prefix» 0)-(Znth i left (0,0)).1))=(Znth (lo-1) «prefix» 0-(Znth i left __default).1):=by rw[←hnth];omega
  have hnext:DirectedOverlapMaximumPrefix left right (i+1) (Znth (lo-1) «prefix» 0-(Znth i left __default).1):=by simpa only[hcalc] using hhnext
  have hsp:
    (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref nb («prefix»)) := by
    have hm_a:=segment_full_merge a na (i) left __default (by omega) (by omega)
    dsimp only[store_segment] at hm_a
    sep_apply hm_a
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((i + 1) <= na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (((@Zlength Int) ((«prefix»))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (PrefixRightMaxima (sorted) («prefix») nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (DirectedOverlapMaximumPrefix left right (i + 1) ((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_9_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ” &&
  “ ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH5 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) > best)) (PreH6 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) < na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) < nb)) (PreH12 : (nb <= 200000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < na)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH21 : (((@Zlength Int) («prefix»)) = nb)) (PreH22 : (SegmentsBounded left)) (PreH23 : (Permutation right sorted)) (PreH24 : (SegmentsBounded sorted)) (PreH25 : (SegmentsSortedByLeft sorted)) (PreH26 : (PrefixRightMaxima sorted «prefix» nb)) (PreH27 : (DirectedOverlapMaximumPrefix left right i best)) (PreH28 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH29 : (lo ≠ (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ” &&
  “ ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)


theorem proof_of_overlap_entail_wit_9_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_9_2 := by
  change canonical_overlap_entail_wit_9_2
  unfold canonical_overlap_entail_wit_9_2
  left
  intro left right a na b nb sorted «prefix» i lo hi best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth i left __default=Znth i left (0,0):=Znth_indep left i __default (0,0) (by omega)
  have hleft:=bounded_nth left i __default H18 (by omega)
  have hbracket:UpperBoundBracket sorted (Znth i left (0,0)).1 lo lo:=by
    simpa only[hnth,show hi=lo from by omega] using H24
  have hhnext:=directed_scan_step left right sorted «prefix» nb i lo best H19 H22 hbracket (by omega) (by omega) (by omega) H23
  have hcalc:max best (max 0 (min (Znth i left (0,0)).2 (Znth (lo-1) «prefix» 0)-(Znth i left (0,0)).1))=((Znth i left __default).2-(Znth i left __default).1):=by rw[←hnth];omega
  have hnext:DirectedOverlapMaximumPrefix left right (i+1) ((Znth i left __default).2-(Znth i left __default).1):=by simpa only[hcalc] using hhnext
  have hsp:
    (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref nb («prefix»)) := by
    have hm_a:=segment_full_merge a na (i) left __default (by omega) (by omega)
    dsimp only[store_segment] at hm_a
    sep_apply hm_a
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((i + 1) <= na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (((@Zlength Int) ((«prefix»))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (PrefixRightMaxima (sorted) («prefix») nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (DirectedOverlapMaximumPrefix left right (i + 1) (((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_9_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH5 : (((Znth (lo - 1) «prefix» (0 : Int)) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH6 : ((Znth (lo - 1) «prefix» (0 : Int)) < ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) < na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) < nb)) (PreH12 : (nb <= 200000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < na)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH21 : (((@Zlength Int) («prefix»)) = nb)) (PreH22 : (SegmentsBounded left)) (PreH23 : (Permutation right sorted)) (PreH24 : (SegmentsBounded sorted)) (PreH25 : (SegmentsSortedByLeft sorted)) (PreH26 : (PrefixRightMaxima sorted «prefix» nb)) (PreH27 : (DirectedOverlapMaximumPrefix left right i best)) (PreH28 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH29 : (lo ≠ (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)


theorem proof_of_overlap_entail_wit_9_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_9_3 := by
  change canonical_overlap_entail_wit_9_3
  unfold canonical_overlap_entail_wit_9_3
  left
  intro left right a na b nb sorted «prefix» i lo hi best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth i left __default=Znth i left (0,0):=Znth_indep left i __default (0,0) (by omega)
  have hleft:=bounded_nth left i __default H18 (by omega)
  have hbracket:UpperBoundBracket sorted (Znth i left (0,0)).1 lo lo:=by
    simpa only[hnth,show hi=lo from by omega] using H24
  have hhnext:=directed_scan_step left right sorted «prefix» nb i lo best H19 H22 hbracket (by omega) (by omega) (by omega) H23
  have hcalc:max best (max 0 (min (Znth i left (0,0)).2 (Znth (lo-1) «prefix» 0)-(Znth i left (0,0)).1))=(best):=by rw[←hnth];omega
  have hnext:DirectedOverlapMaximumPrefix left right (i+1) (best):=by simpa only[hcalc] using hhnext
  have hsp:
    (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref nb («prefix»)) := by
    have hm_a:=segment_full_merge a na (i) left __default (by omega) (by omega)
    dsimp only[store_segment] at hm_a
    sep_apply hm_a
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((i + 1) <= na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (best <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (((@Zlength Int) ((«prefix»))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (PrefixRightMaxima (sorted) («prefix») nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (DirectedOverlapMaximumPrefix left right (i + 1) best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_9_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH2 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) < na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) < nb)) (PreH8 : (nb <= 200000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < na)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo = hi)) (PreH13 : (hi <= nb)) (PreH14 : ((0 : Int) <= best)) (PreH15 : (best <= 1000000000)) (PreH16 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH17 : (((@Zlength Int) («prefix»)) = nb)) (PreH18 : (SegmentsBounded left)) (PreH19 : (Permutation right sorted)) (PreH20 : (SegmentsBounded sorted)) (PreH21 : (SegmentsSortedByLeft sorted)) (PreH22 : (PrefixRightMaxima sorted «prefix» nb)) (PreH23 : (DirectedOverlapMaximumPrefix left right i best)) (PreH24 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH25 : (lo ≠ (0 : Int))) ,
  (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH5 : ((((@Prod.snd Int Int) ((Znth i left __default))) - ((@Prod.fst Int Int) ((Znth i left __default)))) <= best)) (PreH6 : ((Znth (lo - 1) «prefix» (0 : Int)) >= ((@Prod.snd Int Int) ((Znth i left __default))))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) < na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) < nb)) (PreH12 : (nb <= 200000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < na)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo = hi)) (PreH17 : (hi <= nb)) (PreH18 : ((0 : Int) <= best)) (PreH19 : (best <= 1000000000)) (PreH20 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH21 : (((@Zlength Int) («prefix»)) = nb)) (PreH22 : (SegmentsBounded left)) (PreH23 : (Permutation right sorted)) (PreH24 : (SegmentsBounded sorted)) (PreH25 : (SegmentsSortedByLeft sorted)) (PreH26 : (PrefixRightMaxima sorted «prefix» nb)) (PreH27 : (DirectedOverlapMaximumPrefix left right i best)) (PreH28 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH29 : (lo ≠ (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)


theorem proof_of_overlap_entail_wit_9_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_9_4 := by
  change canonical_overlap_entail_wit_9_4
  unfold canonical_overlap_entail_wit_9_4
  left
  intro left right a na b nb sorted «prefix» i lo hi best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth i left __default=Znth i left (0,0):=Znth_indep left i __default (0,0) (by omega)
  have hleft:=bounded_nth left i __default H18 (by omega)
  have hbracket:UpperBoundBracket sorted (Znth i left (0,0)).1 lo lo:=by
    simpa only[hnth,show hi=lo from by omega] using H24
  have hhnext:=directed_scan_step left right sorted «prefix» nb i lo best H19 H22 hbracket (by omega) (by omega) (by omega) H23
  have hcalc:max best (max 0 (min (Znth i left (0,0)).2 (Znth (lo-1) «prefix» 0)-(Znth i left (0,0)).1))=(best):=by rw[←hnth];omega
  have hnext:DirectedOverlapMaximumPrefix left right (i+1) (best):=by simpa only[hcalc] using hhnext
  have hsp:
    (intArray.full pref nb «prefix»)
  ** (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref nb («prefix»)) := by
    have hm_a:=segment_full_merge a na (i) left __default (by omega) (by omega)
    dsimp only[store_segment] at hm_a
    sep_apply hm_a
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((i + 1) <= na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (best <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (((@Zlength Int) ((«prefix»))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (PrefixRightMaxima (sorted) («prefix») nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (DirectedOverlapMaximumPrefix left right (i + 1) best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp state hh⟩

private noncomputable def canonical_overlap_entail_wit_9_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) (pref : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (na = ((@Zlength (Int × Int)) (left)))) (PreH2 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH3 : ((0 : Int) < na)) (PreH4 : (na <= 200000)) (PreH5 : ((0 : Int) < nb)) (PreH6 : (nb <= 200000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < na)) (PreH9 : ((0 : Int) <= lo)) (PreH10 : (lo = hi)) (PreH11 : (hi <= nb)) (PreH12 : ((0 : Int) <= best)) (PreH13 : (best <= 1000000000)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH15 : (((@Zlength Int) («prefix»)) = nb)) (PreH16 : (SegmentsBounded left)) (PreH17 : (Permutation right sorted)) (PreH18 : (SegmentsBounded sorted)) (PreH19 : (SegmentsSortedByLeft sorted)) (PreH20 : (PrefixRightMaxima sorted «prefix» nb)) (PreH21 : (DirectedOverlapMaximumPrefix left right i best)) (PreH22 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH23 : (lo = (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
|--
  EX sorted_2 : (List (Int × Int)), EX prefix_2 : (List Int),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) (prefix_2)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 prefix_2 nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
  ** (intArray.full pref nb prefix_2)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (lo : Int) (hi : Int) (best : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Prod.snd Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH2 : (((@Prod.fst Int Int) ((Znth i left __default))) <= INT_MAX)) (PreH3 : (((@Prod.snd Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH4 : (((@Prod.fst Int Int) ((Znth i left __default))) >= INT_MIN)) (PreH5 : (na = ((@Zlength (Int × Int)) (left)))) (PreH6 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH7 : ((0 : Int) < na)) (PreH8 : (na <= 200000)) (PreH9 : ((0 : Int) < nb)) (PreH10 : (nb <= 200000)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < na)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo = hi)) (PreH15 : (hi <= nb)) (PreH16 : ((0 : Int) <= best)) (PreH17 : (best <= 1000000000)) (PreH18 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH19 : (((@Zlength Int) («prefix»)) = nb)) (PreH20 : (SegmentsBounded left)) (PreH21 : (Permutation right sorted)) (PreH22 : (SegmentsBounded sorted)) (PreH23 : (SegmentsSortedByLeft sorted)) (PreH24 : (PrefixRightMaxima sorted «prefix» nb)) (PreH25 : (DirectedOverlapMaximumPrefix left right i best)) (PreH26 : (UpperBoundBracket sorted ((@Prod.fst Int Int) ((Znth i left __default))) lo hi)) (PreH27 : (lo = (0 : Int))) ,
  (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
|--
  EX sorted_2 : (List (Int × Int)),
  “ (na = ((@Zlength (Int × Int)) (left))) ” &&
  “ (nb = ((@Zlength (Int × Int)) (right))) ” &&
  “ ((0 : Int) < na) ” &&
  “ (na <= 200000) ” &&
  “ ((0 : Int) < nb) ” &&
  “ (nb <= 200000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= na) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = nb) ” &&
  “ (((@Zlength Int) («prefix»)) = nb) ” &&
  “ (SegmentsBounded left) ” &&
  “ (Permutation right sorted_2) ” &&
  “ (SegmentsBounded sorted_2) ” &&
  “ (SegmentsSortedByLeft sorted_2) ” &&
  “ (PrefixRightMaxima sorted_2 «prefix» nb) ” &&
  “ (DirectedOverlapMaximumPrefix left right (i + 1) best) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb sorted_2)
)


theorem proof_of_overlap_entail_wit_9_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_entail_wit_9_5 := by
  change canonical_overlap_entail_wit_9_5
  unfold canonical_overlap_entail_wit_9_5
  left
  intro left right a na b nb sorted «prefix» i lo hi best pref __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hnth:Znth i left __default=Znth i left (0,0):=Znth_indep left i __default (0,0) (by omega)
  have hleft:=bounded_nth left i __default H16 (by omega)
  have hbracket:UpperBoundBracket sorted (Znth i left (0,0)).1 lo lo:=by
    simpa only[hnth,show hi=lo from by omega] using H22
  have hbr0:UpperBoundBracket sorted (Znth i left (0,0)).1 0 0:=by simpa only[H23] using hbracket
  have hnext:=directed_empty_step left right sorted i best H17 hbr0 H21
  have hsp:
    (SegArray.full a i ((@sublist (Int × Int)) ((0 : Int)) (i) (left)))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (((@Prod.fst Int Int) ((Znth i left __default)))))
  ** ((&(((a + (i * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (((@Prod.snd Int Int) ((Znth i left __default)))))
  ** (SegArray.full (a + ((i + 1) * sizeof("Seg"))) ((na - i) - 1) ((@sublist (Int × Int)) ((i + 1)) (na) (left)))
  ** (SegArray.full b nb sorted)
  ** (intArray.full pref nb «prefix»)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted))
  ** (intArray.full pref nb («prefix»)) := by
    have hm_a:=segment_full_merge a na (i) left __default (by omega) (by omega)
    dsimp only[store_segment] at hm_a
    sep_apply hm_a
    cancel
  have hp0 : (na = ((@Zlength (Int × Int)) (left))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) < na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (na <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) < nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (nb <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((i + 1) <= na) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (best <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (((@Zlength Int) ((«prefix»))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (SegmentsBounded left) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (SegmentsSortedByLeft (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (PrefixRightMaxima (sorted) («prefix») nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (DirectedOverlapMaximumPrefix left right (i + 1) best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,«prefix»,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp state hh⟩

private noncomputable def canonical_overlap_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i >= na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
|--
  EX right_after : (List (Int × Int)),
  “ (((@Zlength (Int × Int)) (right_after)) = nb) ” &&
  “ (Permutation right right_after) ” &&
  “ (SegmentsBounded right_after) ” &&
  “ (DirectedOverlapMaximum left right best) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 1000000000) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb right_after)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) (sorted : (List (Int × Int))) («prefix» : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i >= na)) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) < na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) < nb)) (PreH7 : (nb <= 200000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= na)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 1000000000)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = nb)) (PreH13 : (((@Zlength Int) («prefix»)) = nb)) (PreH14 : (SegmentsBounded left)) (PreH15 : (Permutation right sorted)) (PreH16 : (SegmentsBounded sorted)) (PreH17 : (SegmentsSortedByLeft sorted)) (PreH18 : (PrefixRightMaxima sorted «prefix» nb)) (PreH19 : (DirectedOverlapMaximumPrefix left right i best)) ,
  TT && emp 
|--
  “ (DirectedOverlapMaximum left right best) ”
  &&  emp
)


theorem proof_of_overlap_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_return_wit_1 := by
  change canonical_overlap_return_wit_1
  unfold canonical_overlap_return_wit_1
  left
  intro left right a na b nb sorted «prefix» i best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hfinal:DirectedOverlapMaximum left right best:=by
    have he:i=Zlength left:=by omega
    simpa only[he] using H19
  have hsp:
    (SegArray.full a na left)
  ** (SegArray.full b nb sorted)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (sorted)) := by
    cancel
  have hp0 : (((@Zlength (Int × Int)) ((sorted))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (Permutation right (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (SegmentsBounded (sorted)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (DirectedOverlapMaximum left right best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) <= best) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : (best <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨sorted,hp0,hp1,hp2,hp3,hp4,hp5,hsp state hh⟩

private noncomputable def canonical_overlap_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (na = (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) <= na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left)) (PreH9 : (SegmentsBounded right)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  EX right_after : (List (Int × Int)),
  “ (((@Zlength (Int × Int)) (right_after)) = nb) ” &&
  “ (Permutation right right_after) ” &&
  “ (SegmentsBounded right_after) ” &&
  “ (DirectedOverlapMaximum left right (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb right_after)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) ,
forall (PreH1 : (na = (0 : Int))) (PreH2 : (na = ((@Zlength (Int × Int)) (left)))) (PreH3 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH4 : ((0 : Int) <= na)) (PreH5 : (na <= 200000)) (PreH6 : ((0 : Int) <= nb)) (PreH7 : (nb <= 200000)) (PreH8 : (SegmentsBounded left)) (PreH9 : (SegmentsBounded right)) ,
  TT && emp 
|--
  “ (DirectedOverlapMaximum left right (0 : Int)) ” &&
  “ (Permutation right right) ”
  &&  emp
)


theorem proof_of_overlap_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_return_wit_2 := by
  change canonical_overlap_return_wit_2
  unfold canonical_overlap_return_wit_2
  left
  intro left right a na b nb H1 H2 H3 H4 H5 H6 H7 H8 H9
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hfinal:DirectedOverlapMaximum left right 0:=by
    unfold DirectedOverlapMaximum
    rw[show Zlength left=0 from by omega];exact directed_zero left right
  have hperm:Permutation right right:=List.Perm.refl right
  have hsp:
    (SegArray.full a na left)
  ** (SegArray.full b nb right)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (right)) := by
    cancel
  have hp0 : (((@Zlength (Int × Int)) ((right))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (Permutation right (right)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (SegmentsBounded (right)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (DirectedOverlapMaximum left right (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : ((0 : Int) <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨right,hp0,hp1,hp2,hp3,hp4,hp5,hsp state hh⟩

private noncomputable def canonical_overlap_return_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (nb = (0 : Int))) (PreH2 : (na ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) <= na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left)) (PreH10 : (SegmentsBounded right)) ,
  (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  EX right_after : (List (Int × Int)),
  “ (((@Zlength (Int × Int)) (right_after)) = nb) ” &&
  “ (Permutation right right_after) ” &&
  “ (SegmentsBounded right_after) ” &&
  “ (DirectedOverlapMaximum left right (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ”
  &&  (SegArray.full a na left)
  ** (SegArray.full b nb right_after)
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (na : Int) (nb : Int) ,
forall (PreH1 : (nb = (0 : Int))) (PreH2 : (na ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) <= na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left)) (PreH10 : (SegmentsBounded right)) ,
  TT && emp 
|--
  “ (DirectedOverlapMaximum left right (0 : Int)) ” &&
  “ (Permutation right right) ”
  &&  emp
)


theorem proof_of_overlap_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_return_wit_3 := by
  change canonical_overlap_return_wit_3
  unfold canonical_overlap_return_wit_3
  left
  intro left right a na b nb H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hr:right=[]:=by
    apply List.length_eq_zero_iff.mp
    have hz:Zlength right=0:=by omega
    change (right.length:Int)=0 at hz
    omega
  have hfinal:DirectedOverlapMaximum left right 0:=by rw[hr];exact directed_empty_right left
  have hperm:Permutation right right:=List.Perm.refl right
  have hsp:
    (SegArray.full a na left)
  ** (SegArray.full b nb right)
    |-- (SegArray.full a na left)
  ** (SegArray.full b nb (right)) := by
    cancel
  have hp0 : (((@Zlength (Int × Int)) ((right))) = nb) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (Permutation right (right)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (SegmentsBounded (right)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (DirectedOverlapMaximum left right (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : ((0 : Int) <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨right,hp0,hp1,hp2,hp3,hp4,hp5,hsp state hh⟩

private noncomputable def canonical_overlap_partial_solve_wit_1_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (nb ≠ (0 : Int))) (PreH2 : (na ≠ (0 : Int))) (PreH3 : (na = ((@Zlength (Int × Int)) (left)))) (PreH4 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH5 : ((0 : Int) <= na)) (PreH6 : (na <= 200000)) (PreH7 : ((0 : Int) <= nb)) (PreH8 : (nb <= 200000)) (PreH9 : (SegmentsBounded left)) (PreH10 : (SegmentsBounded right)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  “ (SegmentAllocationSize sizeof("Seg") 1) ”
) ∨
(
forall (left : (List (Int × Int))) (right : (List (Int × Int))) (a : Int) (na : Int) (b : Int) (nb : Int) ,
forall (PreH1 : (nb <= INT_MAX)) (PreH2 : (na <= INT_MAX)) (PreH3 : (nb >= INT_MIN)) (PreH4 : (na >= INT_MIN)) (PreH5 : (nb ≠ (0 : Int))) (PreH6 : (na ≠ (0 : Int))) (PreH7 : (na = ((@Zlength (Int × Int)) (left)))) (PreH8 : (nb = ((@Zlength (Int × Int)) (right)))) (PreH9 : ((0 : Int) <= na)) (PreH10 : (na <= 200000)) (PreH11 : ((0 : Int) <= nb)) (PreH12 : (nb <= 200000)) (PreH13 : (SegmentsBounded left)) (PreH14 : (SegmentsBounded right)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "na" ) )) # Int |-> (na))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "nb" ) )) # Int |-> (nb))
  ** (SegArray.full a na left)
  ** (SegArray.full b nb right)
|--
  “ (SegmentAllocationSize sizeof("Seg") 1) ”
)


theorem proof_of_overlap_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.overlap_partial_solve_wit_1_pure := by
  change canonical_overlap_partial_solve_wit_1_pure
  unfold canonical_overlap_partial_solve_wit_1_pure
  left
  intro left right a na b nb H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have halloc:SegmentAllocationSize sizeof("Seg") 1:=by unfold SegmentAllocationSize;rw[Int.one_mul]
  have hp0 : (nb = ((@Zlength (Int × Int)) (right))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (SegmentsBounded right) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (SegmentAllocationSize sizeof("Seg") 1) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (SegArray.undef_full retval_2 n)
  ** (SegArray.undef_full retval n)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  EX increasing : (List (Int × Int)), EX decreasing : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (increasing)) = (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (decreasing)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (999999999 * (0 : Int))) ” &&
  “ (SolverScanState values b_data (0 : Int) (0 : Int) increasing decreasing) ” &&
  “ (SegmentsBounded increasing) ” &&
  “ (SegmentsBounded decreasing) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full retval (0 : Int) increasing)
  ** (SegArray.undef_full (retval + ((0 : Int) * sizeof("Seg"))) (n - (0 : Int)))
  ** (SegArray.full retval_2 (0 : Int) decreasing)
  ** (SegArray.undef_full (retval_2 + ((0 : Int) * sizeof("Seg"))) (n - (0 : Int)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  (SegArray.undef_full retval_2 n)
  ** (SegArray.undef_full retval n)
|--
  EX increasing : (List (Int × Int)), EX decreasing : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (increasing)) = (0 : Int)) ” &&
  “ (((@Zlength (Int × Int)) (decreasing)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (999999999 * (0 : Int))) ” &&
  “ (SolverScanState values b_data (0 : Int) (0 : Int) increasing decreasing) ” &&
  “ (SegmentsBounded increasing) ” &&
  “ (SegmentsBounded decreasing) ”
  &&  (SegArray.full retval (0 : Int) increasing)
  ** (SegArray.undef_full (retval + ((0 : Int) * sizeof("Seg"))) (n - (0 : Int)))
  ** (SegArray.full retval_2 (0 : Int) decreasing)
  ** (SegArray.undef_full (retval_2 + ((0 : Int) * sizeof("Seg"))) (n - (0 : Int)))
)


theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  left
  intro values b_data n a b retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hscan:=scan_init values b_data
  have hempty:SegmentsBounded []:=.nil
  have ha:∀k,0≤k ∧ k<n→1≤Znth k values 0 ∧ Znth k values 0≤1000000000:=by simpa only[H8] using H6
  have hb:∀k,0≤k ∧ k<n→1≤Znth k b_data 0 ∧ Znth k b_data 0≤1000000000:=by simpa only[H5,H8] using H7
  have hsp:
    (SegArray.undef_full retval_2 n)
  ** (SegArray.undef_full retval n)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
    |-- (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full retval (0 : Int) (([])))
  ** (SegArray.undef_full (retval + ((0 : Int) * sizeof("Seg"))) (n - (0 : Int)))
  ** (SegArray.full retval_2 (0 : Int) (([])))
  ** (SegArray.undef_full (retval_2 + ((0 : Int) * sizeof("Seg"))) (n - (0 : Int))) := by
    simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    have he1:emp |-- SegArray.full retval 0 []:=(segment_empty retval).2
    have he2:emp |-- SegArray.full retval_2 0 []:=(segment_empty retval_2).2
    cancel
    exact naive_C_Rules.toContext.derivable1_trans _ _ _ (naive_C_Rules.toContext.derivable1_sepcon_emp_r emp) (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ he1 he2)
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (n <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (((@Zlength (Int × Int)) ((([])))) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (((@Zlength (Int × Int)) ((([])))) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : ((0 : Int) <= (999999999 * (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (SolverScanState values b_data (0 : Int) (0 : Int) (([])) (([]))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (SegmentsBounded (([]))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp18 : (SegmentsBounded (([]))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨([]),([]),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) < (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= nx)) (PreH12 : (nx <= i)) (PreH13 : ((0 : Int) <= ny)) (PreH14 : (ny <= i)) (PreH15 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH16 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= (999999999 * i))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) < (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_2)
  ** ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |->_)
  ** ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof("Seg"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) < (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= nx)) (PreH12 : (nx <= i)) (PreH13 : ((0 : Int) <= ny)) (PreH14 : (ny <= i)) (PreH15 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH16 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= (999999999 * i))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)), EX x_2 : Int, EX x_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) < (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (x_3))
  ** ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (x_2))
  ** (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof("Seg"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
)


theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  left
  intro values b_data n a b increasing decreasing i nx ny base x y H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hsp:
    (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
    |-- (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx (increasing))
  ** ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |->_)
  ** ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof("Seg"))) ((n - nx) - 1))
  ** (SegArray.full y ny (decreasing))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny)) := by
    have hh:=undef_full_head (x+nx*sizeof("Seg")) (n-nx) (by omega)
    unfold undef_segment at hh
    simp only[Int.zero_mul,Int.add_zero] at hh
    sep_apply hh
    have he:x+nx*sizeof("Seg")+sizeof("Seg")=x+(nx+1)*sizeof("Seg"):=by ring
    simp only[he]
    cancel
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (n <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (nx <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : ((0 : Int) <= ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (ny <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (((@Zlength (Int × Int)) ((increasing))) = nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (((@Zlength (Int × Int)) ((decreasing))) = ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : ((0 : Int) <= base) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (base <= (999999999 * i)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) < (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp18 : (SolverScanState values b_data i base (increasing) (decreasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp19 : (SegmentsBounded (increasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp20 : (SegmentsBounded (decreasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨increasing,decreasing,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) > (0 : Int))) (PreH2 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= nx)) (PreH13 : (nx <= i)) (PreH14 : ((0 : Int) <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH17 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH18 : ((0 : Int) <= base)) (PreH19 : (base <= (999999999 * i))) (PreH20 : (SolverScanState values b_data i base increasing decreasing)) (PreH21 : (SegmentsBounded increasing)) (PreH22 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) > (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing_2)
  ** ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |->_)
  ** ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof("Seg"))) ((n - ny) - 1))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) > (0 : Int))) (PreH2 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= nx)) (PreH13 : (nx <= i)) (PreH14 : ((0 : Int) <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH17 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH18 : ((0 : Int) <= base)) (PreH19 : (base <= (999999999 * i))) (PreH20 : (SolverScanState values b_data i base increasing decreasing)) (PreH21 : (SegmentsBounded increasing)) (PreH22 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)), EX x_2 : Int, EX x_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= i) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= i) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * i)) ” &&
  “ (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) > (0 : Int)) ” &&
  “ (SolverScanState values b_data i base increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> (x_3))
  ** ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> (x_2))
  ** (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof("Seg"))) ((n - ny) - 1))
)


theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  left
  intro values b_data n a b increasing decreasing i nx ny base x y H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hsp:
    (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
    |-- (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx (increasing))
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny (decreasing))
  ** ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |->_)
  ** ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |->_)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof("Seg"))) ((n - ny) - 1)) := by
    have hh:=undef_full_head (y+ny*sizeof("Seg")) (n-ny) (by omega)
    unfold undef_segment at hh
    simp only[Int.zero_mul,Int.add_zero] at hh
    sep_apply hh
    have he:y+ny*sizeof("Seg")+sizeof("Seg")=y+(ny+1)*sizeof("Seg"):=by ring
    simp only[he]
    cancel
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (n <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (nx <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : ((0 : Int) <= ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (ny <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (((@Zlength (Int × Int)) ((increasing))) = nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (((@Zlength (Int × Int)) ((decreasing))) = ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : ((0 : Int) <= base) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (base <= (999999999 * i)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) > (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp18 : (SolverScanState values b_data i base (increasing) (decreasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp19 : (SegmentsBounded (increasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp20 : (SegmentsBounded (decreasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨increasing,decreasing,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_4_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d < (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> ((Znth i values (0 : Int))))
  ** ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> ((Znth i b_data (0 : Int))))
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof("Seg"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (nx + 1)) ” &&
  “ ((nx + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = (nx + 1)) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= (base - d)) ” &&
  “ ((base - d) <= (999999999 * (i + 1))) ” &&
  “ (SolverScanState values b_data (i + 1) (base - d) increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x (nx + 1) increasing_2)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof("Seg"))) (n - (nx + 1)))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Znth i b_data (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth i values (0 : Int)) <= INT_MAX)) (PreH3 : ((Znth i b_data (0 : Int)) >= INT_MIN)) (PreH4 : ((Znth i values (0 : Int)) >= INT_MIN)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= nx)) (PreH14 : (nx <= i)) (PreH15 : ((0 : Int) <= ny)) (PreH16 : (ny <= i)) (PreH17 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH18 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH19 : ((0 : Int) <= base)) (PreH20 : (base <= (999999999 * i))) (PreH21 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH22 : (d < (0 : Int))) (PreH23 : (SolverScanState values b_data i base increasing decreasing)) (PreH24 : (SegmentsBounded increasing)) (PreH25 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> ((Znth i values (0 : Int))))
  ** ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> ((Znth i b_data (0 : Int))))
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof("Seg"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (nx + 1)) ” &&
  “ ((nx + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = (nx + 1)) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= (base - d)) ” &&
  “ ((base - d) <= (999999999 * (i + 1))) ” &&
  “ (SolverScanState values b_data (i + 1) (base - d) increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (SegArray.full x (nx + 1) increasing_2)
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof("Seg"))) (n - (nx + 1)))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
)


theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_entail_wit_4_1 := by
  change canonical_solver_entail_wit_4_1
  unfold canonical_solver_entail_wit_4_1
  left
  intro values b_data n a b increasing decreasing i nx ny base d x y H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have ha:=H5 i (by omega)
  have hb:=H6 i (by omega)
  have hstep:=scan_step values b_data i base increasing decreasing (by omega) H19
  have hc1:(Znth i values 0<Znth i b_data 0):=by omega
  have hc2:¬(Znth i b_data 0<Znth i values 0):=by omega
  simp only[if_pos hc1,if_neg hc2] at hstep
  have hcost:base+|Znth i values 0-Znth i b_data 0|=base-d:=by simp only[abs_eq_max_neg];omega
  rw[hcost] at hstep
  have hbounded:=bounded_snoc increasing (Znth i values 0) (Znth i b_data 0) H20 (by omega)
  have hsp:
    (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> ((Znth i values (0 : Int))))
  ** ((&(((x + (nx * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> ((Znth i b_data (0 : Int))))
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof("Seg"))) ((n - nx) - 1))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
    |-- (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x (nx + 1) ((increasing++[(Znth i values 0,Znth i b_data 0)])))
  ** (SegArray.undef_full (x + ((nx + 1) * sizeof("Seg"))) (n - (nx + 1)))
  ** (SegArray.full y ny (decreasing))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny)) := by
    have hh:=segment_snoc x nx increasing (Znth i values 0,Znth i b_data 0) H13
    dsimp only[store_segment] at hh
    sep_apply hh
    simp only[show n-(nx+1)=n-nx-1 from by omega]
    cancel
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (n <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= (nx + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : ((nx + 1) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : ((0 : Int) <= ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (ny <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (((@Zlength (Int × Int)) (((increasing++[(Znth i values 0,Znth i b_data 0)])))) = (nx + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (((@Zlength (Int × Int)) ((decreasing))) = ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : ((0 : Int) <= (base - d)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : ((base - d) <= (999999999 * (i + 1))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (SolverScanState values b_data (i + 1) (base - d) ((increasing++[(Znth i values 0,Znth i b_data 0)])) (decreasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (SegmentsBounded ((increasing++[(Znth i values 0,Znth i b_data 0)]))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp18 : (SegmentsBounded (decreasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨(increasing++[(Znth i values 0,Znth i b_data 0)]),decreasing,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_4_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= nx)) (PreH10 : (nx <= i)) (PreH11 : ((0 : Int) <= ny)) (PreH12 : (ny <= i)) (PreH13 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH14 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= (999999999 * i))) (PreH17 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH18 : (d > (0 : Int))) (PreH19 : (SolverScanState values b_data i base increasing decreasing)) (PreH20 : (SegmentsBounded increasing)) (PreH21 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> ((Znth i b_data (0 : Int))))
  ** ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> ((Znth i values (0 : Int))))
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof("Seg"))) ((n - ny) - 1))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= (i + 1)) ” &&
  “ ((0 : Int) <= (ny + 1)) ” &&
  “ ((ny + 1) <= (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = (ny + 1)) ” &&
  “ ((0 : Int) <= (base + d)) ” &&
  “ ((base + d) <= (999999999 * (i + 1))) ” &&
  “ (SolverScanState values b_data (i + 1) (base + d) increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y (ny + 1) decreasing_2)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof("Seg"))) (n - (ny + 1)))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (d : Int) (x : Int) (y : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth i b_data (0 : Int)) <= INT_MAX)) (PreH3 : ((Znth i values (0 : Int)) >= INT_MIN)) (PreH4 : ((Znth i b_data (0 : Int)) >= INT_MIN)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= nx)) (PreH14 : (nx <= i)) (PreH15 : ((0 : Int) <= ny)) (PreH16 : (ny <= i)) (PreH17 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH18 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH19 : ((0 : Int) <= base)) (PreH20 : (base <= (999999999 * i))) (PreH21 : (d = ((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))))) (PreH22 : (d > (0 : Int))) (PreH23 : (SolverScanState values b_data i base increasing decreasing)) (PreH24 : (SegmentsBounded increasing)) (PreH25 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> ((Znth i b_data (0 : Int))))
  ** ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> ((Znth i values (0 : Int))))
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof("Seg"))) ((n - ny) - 1))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= (i + 1)) ” &&
  “ ((0 : Int) <= (ny + 1)) ” &&
  “ ((ny + 1) <= (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = (ny + 1)) ” &&
  “ ((0 : Int) <= (base + d)) ” &&
  “ ((base + d) <= (999999999 * (i + 1))) ” &&
  “ (SolverScanState values b_data (i + 1) (base + d) increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y (ny + 1) decreasing_2)
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof("Seg"))) (n - (ny + 1)))
)


theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_entail_wit_4_2 := by
  change canonical_solver_entail_wit_4_2
  unfold canonical_solver_entail_wit_4_2
  left
  intro values b_data n a b increasing decreasing i nx ny base d x y H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have ha:=H5 i (by omega)
  have hb:=H6 i (by omega)
  have hstep:=scan_step values b_data i base increasing decreasing (by omega) H19
  have hc1:¬(Znth i values 0<Znth i b_data 0):=by omega
  have hc2:(Znth i b_data 0<Znth i values 0):=by omega
  simp only[if_neg hc1,if_pos hc2] at hstep
  have hcost:base+|Znth i values 0-Znth i b_data 0|=base+d:=by simp only[abs_eq_max_neg];omega
  rw[hcost] at hstep
  have hbounded:=bounded_snoc decreasing (Znth i b_data 0) (Znth i values 0) H21 (by omega)
  have hsp:
    (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "l")) # Int |-> ((Znth i b_data (0 : Int))))
  ** ((&(((y + (ny * sizeof("Seg"))) # "Seg")  ->ₛ "r")) # Int |-> ((Znth i values (0 : Int))))
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof("Seg"))) ((n - ny) - 1))
    |-- (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx (increasing))
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y (ny + 1) ((decreasing++[(Znth i b_data 0,Znth i values 0)])))
  ** (SegArray.undef_full (y + ((ny + 1) * sizeof("Seg"))) (n - (ny + 1))) := by
    have hh:=segment_snoc y ny decreasing (Znth i b_data 0,Znth i values 0) H14
    dsimp only[store_segment] at hh
    sep_apply hh
    simp only[show n-(ny+1)=n-ny-1 from by omega]
    cancel
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (n <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (nx <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : ((0 : Int) <= (ny + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : ((ny + 1) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (((@Zlength (Int × Int)) ((increasing))) = nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (((@Zlength (Int × Int)) (((decreasing++[(Znth i b_data 0,Znth i values 0)])))) = (ny + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : ((0 : Int) <= (base + d)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : ((base + d) <= (999999999 * (i + 1))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (SolverScanState values b_data (i + 1) (base + d) (increasing) ((decreasing++[(Znth i b_data 0,Znth i values 0)]))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (SegmentsBounded (increasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp18 : (SegmentsBounded ((decreasing++[(Znth i b_data 0,Znth i values 0)]))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨increasing,(decreasing++[(Znth i b_data 0,Znth i values 0)]),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_4_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) <= (0 : Int))) (PreH2 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= nx)) (PreH13 : (nx <= i)) (PreH14 : ((0 : Int) <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH17 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH18 : ((0 : Int) <= base)) (PreH19 : (base <= (999999999 * i))) (PreH20 : (SolverScanState values b_data i base increasing decreasing)) (PreH21 : (SegmentsBounded increasing)) (PreH22 : (SegmentsBounded decreasing)) ,
  (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  EX increasing_2 : (List (Int × Int)), EX decreasing_2 : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= (i + 1)) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= (i + 1)) ” &&
  “ (((@Zlength (Int × Int)) (increasing_2)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_2)) = ny) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * (i + 1))) ” &&
  “ (SolverScanState values b_data (i + 1) base increasing_2 decreasing_2) ” &&
  “ (SegmentsBounded increasing_2) ” &&
  “ (SegmentsBounded decreasing_2) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_2)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing_2)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) <= (0 : Int))) (PreH2 : (((Znth i values (0 : Int)) - (Znth i b_data (0 : Int))) >= (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= nx)) (PreH13 : (nx <= i)) (PreH14 : ((0 : Int) <= ny)) (PreH15 : (ny <= i)) (PreH16 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH17 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH18 : ((0 : Int) <= base)) (PreH19 : (base <= (999999999 * i))) (PreH20 : (SolverScanState values b_data i base increasing decreasing)) (PreH21 : (SegmentsBounded increasing)) (PreH22 : (SegmentsBounded decreasing)) ,
  TT && emp 
|--
  “ (SolverScanState values b_data (i + 1) base increasing decreasing) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_4_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_entail_wit_4_3 := by
  change canonical_solver_entail_wit_4_3
  unfold canonical_solver_entail_wit_4_3
  left
  intro values b_data n a b increasing decreasing i nx ny base x y H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have ha:=H8 i (by omega)
  have hb:=H9 i (by omega)
  have hstep:=scan_step values b_data i base increasing decreasing (by omega) H20
  have hc1:¬(Znth i values 0<Znth i b_data 0):=by omega
  have hc2:¬(Znth i b_data 0<Znth i values 0):=by omega
  simp only[if_neg hc1,if_neg hc2] at hstep
  have hcost:base+|Znth i values 0-Znth i b_data 0|=base:=by simp only[abs_eq_max_neg];omega
  rw[hcost] at hstep
  have hsp:
    (intArray.full b n b_data)
  ** (intArray.full a n values)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
    |-- (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx (increasing))
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny (decreasing))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny)) := by
    cancel
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (n <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (nx <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : ((0 : Int) <= ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (ny <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (((@Zlength (Int × Int)) ((increasing))) = nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (((@Zlength (Int × Int)) ((decreasing))) = ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : ((0 : Int) <= base) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (base <= (999999999 * (i + 1))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (SolverScanState values b_data (i + 1) base (increasing) (decreasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp17 : (SegmentsBounded (increasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp18 : (SegmentsBounded (decreasing)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨increasing,decreasing,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) ” &&
  “ (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n))))) ” &&
  “ (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n))))) ” &&
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= n) ” &&
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= n) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * n)) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n))) ” &&
  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n))) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (increasing : (List (Int × Int))) (decreasing : (List (Int × Int))) (i : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= nx)) (PreH11 : (nx <= i)) (PreH12 : ((0 : Int) <= ny)) (PreH13 : (ny <= i)) (PreH14 : (((@Zlength (Int × Int)) (increasing)) = nx)) (PreH15 : (((@Zlength (Int × Int)) (decreasing)) = ny)) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= (999999999 * i))) (PreH18 : (SolverScanState values b_data i base increasing decreasing)) (PreH19 : (SegmentsBounded increasing)) (PreH20 : (SegmentsBounded decreasing)) ,
  (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  “ (SegmentsBounded (DecreasingIntervals (values) (b_data) (n))) ” &&
  “ (SegmentsBounded (IncreasingIntervals (values) (b_data) (n))) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n))))) ” &&
  “ (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n))))) ”
  &&  (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
)


theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  left
  intro values b_data n a b increasing decreasing i nx ny base x y H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hi:i=n:=by omega
  have hinc:increasing=IncreasingIntervals values b_data n:=by simpa only[hi] using H18.1
  have hdec:decreasing=DecreasingIntervals values b_data n:=by simpa only[hi] using H18.2.1
  have hbase:base=PairDistanceSum values b_data:=by simpa only[hi,H2] using H18.2.2
  have hnx:nx=Zlength (IncreasingIntervals values b_data n):=by rw[←hinc];omega
  have hny:ny=Zlength (DecreasingIntervals values b_data n):=by rw[←hdec];omega
  have hbinc:SegmentsBounded (IncreasingIntervals values b_data n):=hinc ▸ H19
  have hbdec:SegmentsBounded (DecreasingIntervals values b_data n):=hdec ▸ H20
  have hsp:
    (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
    |-- (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx (IncreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny (DecreasingIntervals (values) (b_data) (n)))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny)) := by
    simp only[←hinc,←hdec]
    cancel
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (n <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n))))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : ((0 : Int) <= nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (nx <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : ((0 : Int) <= ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (ny <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : ((0 : Int) <= base) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp13 : (base <= (999999999 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp14 : (base = (PairDistanceSum (values) (b_data))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp15 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp16 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  (SegArray.full y ny right_after)
  ** (SegArray.full x nx right_after_2)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  EX increasing_after : (List (Int × Int)), EX decreasing_after : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * n)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 1000000000) ” &&
  “ (SwappingOverlapMaximum values b_data retval) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval))) ” &&
  “ (((@Zlength (Int × Int)) (increasing_after)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_after)) = ny) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (nx : Int) (ny : Int) (base : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval))) ” &&
  “ (SwappingOverlapMaximum values b_data retval) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_6_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_entail_wit_6_1 := by
  change canonical_solver_entail_wit_6_1
  unfold canonical_solver_entail_wit_6_1
  left
  intro values b_data n a b nx ny base x y retval left retval_2 right_after H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrev:DirectedOverlapMaximum (DecreasingIntervals values b_data n) (IncreasingIntervals values b_data n) retval_2:=by
    apply directed_perm_left left (DecreasingIntervals values b_data n) (IncreasingIntervals values b_data n) retval_2 H9.symm
    simpa only[H14] using H5
  have hmax:=swapping_from_directed values b_data (IncreasingIntervals values b_data n) (DecreasingIntervals values b_data n) retval retval_2 (by rw[H14]) (by rw[H14]) H11 hrev
  have hbest:max retval retval_2=retval:=by omega
  rw[hbest] at hmax
  have hspec:=final_spec values b_data base retval H15 H28 hmax
  have hsp:
    (SegArray.full y ny left)
  ** (SegArray.full x nx right_after)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
    |-- (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx (right_after))
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny (left))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny)) := by
    cancel
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (n <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : (base = (PairDistanceSum (values) (b_data))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : ((0 : Int) <= base) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : (base <= (999999999 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((0 : Int) <= retval) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : (retval <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (SwappingOverlapMaximum values b_data retval) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (((@Zlength (Int × Int)) ((right_after))) = nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (((@Zlength (Int × Int)) ((left))) = ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨right_after,left,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (nx : Int) (ny : Int) (base : Int) (x : Int) (y : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  (SegArray.full y ny right_after)
  ** (SegArray.full x nx right_after_2)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  EX increasing_after : (List (Int × Int)), EX decreasing_after : (List (Int × Int)),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (base = (PairDistanceSum (values) (b_data))) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= (999999999 * n)) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= 1000000000) ” &&
  “ (SwappingOverlapMaximum values b_data retval_2) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval_2))) ” &&
  “ (((@Zlength (Int × Int)) (increasing_after)) = nx) ” &&
  “ (((@Zlength (Int × Int)) (decreasing_after)) = ny) ”
  &&  (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (nx : Int) (ny : Int) (base : Int) (retval : Int) (right_after : (List (Int × Int))) (retval_2 : Int) (right_after_2 : (List (Int × Int))) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (((@Zlength (Int × Int)) (right_after_2)) = nx)) (PreH3 : (Permutation (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) right_after_2)) (PreH4 : (SegmentsBounded right_after_2)) (PreH5 : (DirectedOverlapMaximum right_after (IncreasingIntervals (values) (b_data) (((@Zlength Int) (values)))) retval_2)) (PreH6 : ((0 : Int) <= retval_2)) (PreH7 : (retval_2 <= 1000000000)) (PreH8 : (((@Zlength (Int × Int)) (right_after)) = ny)) (PreH9 : (Permutation (DecreasingIntervals (values) (b_data) (n)) right_after)) (PreH10 : (SegmentsBounded right_after)) (PreH11 : (DirectedOverlapMaximum (IncreasingIntervals (values) (b_data) (n)) (DecreasingIntervals (values) (b_data) (n)) retval)) (PreH12 : ((0 : Int) <= retval)) (PreH13 : (retval <= 1000000000)) (PreH14 : (n = ((@Zlength Int) (values)))) (PreH15 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k b_data (0 : Int))) ∧ ((Znth k b_data (0 : Int)) <= 1000000000)))) (PreH20 : (nx = ((@Zlength (Int × Int)) ((IncreasingIntervals (values) (b_data) (n)))))) (PreH21 : (ny = ((@Zlength (Int × Int)) ((DecreasingIntervals (values) (b_data) (n)))))) (PreH22 : ((0 : Int) <= nx)) (PreH23 : (nx <= n)) (PreH24 : ((0 : Int) <= ny)) (PreH25 : (ny <= n)) (PreH26 : ((0 : Int) <= base)) (PreH27 : (base <= (999999999 * n))) (PreH28 : (base = (PairDistanceSum (values) (b_data)))) (PreH29 : (SegmentsBounded (IncreasingIntervals (values) (b_data) (n)))) (PreH30 : (SegmentsBounded (DecreasingIntervals (values) (b_data) (n)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval_2))) ” &&
  “ (SwappingOverlapMaximum values b_data retval_2) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_entail_wit_6_2 := by
  change canonical_solver_entail_wit_6_2
  unfold canonical_solver_entail_wit_6_2
  left
  intro values b_data n a b nx ny base x y retval left retval_2 right_after H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hrev:DirectedOverlapMaximum (DecreasingIntervals values b_data n) (IncreasingIntervals values b_data n) retval_2:=by
    apply directed_perm_left left (DecreasingIntervals values b_data n) (IncreasingIntervals values b_data n) retval_2 H9.symm
    simpa only[H14] using H5
  have hmax:=swapping_from_directed values b_data (IncreasingIntervals values b_data n) (DecreasingIntervals values b_data n) retval retval_2 (by rw[H14]) (by rw[H14]) H11 hrev
  have hbest:max retval retval_2=retval_2:=by omega
  rw[hbest] at hmax
  have hspec:=final_spec values b_data base retval_2 H15 H28 hmax
  have hsp:
    (SegArray.full y ny left)
  ** (SegArray.full x nx right_after)
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
    |-- (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** (SegArray.full x nx (right_after))
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** (SegArray.full y ny (left))
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny)) := by
    cancel
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp3 : (n <= 200000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp4 : (base = (PairDistanceSum (values) (b_data))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp5 : ((0 : Int) <= base) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp6 : (base <= (999999999 * n)) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp7 : ((0 : Int) <= retval_2) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp8 : (retval_2 <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp9 : (SwappingOverlapMaximum values b_data retval_2) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * retval_2))) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp11 : (((@Zlength (Int × Int)) ((right_after))) = nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp12 : (((@Zlength (Int × Int)) ((left))) = ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  exact ⟨right_after,left,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp state hh⟩

private noncomputable def canonical_solver_partial_solve_wit_1_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "y" ) )) # Ptr |->_)
  ** (SegArray.undef_full retval n)
  ** ((( &( "x" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ (SegmentAllocationSize (n * sizeof("Seg")) n) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (retval : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 200000)) (PreH6 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "y" ) )) # Ptr |->_)
  ** (SegArray.undef_full retval n)
  ** ((( &( "x" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ (SegmentAllocationSize (n * sizeof("Seg")) n) ”
)


theorem proof_of_solver_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_partial_solve_wit_1_pure := by
  change canonical_solver_partial_solve_wit_1_pure
  unfold canonical_solver_partial_solve_wit_1_pure
  left
  intro values b_data n a b retval H1 H2 H3 H4 H5 H6 H7
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have halloc:SegmentAllocationSize (n*sizeof("Seg")) n:=rfl
  have hp0 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (SegmentAllocationSize (n * sizeof("Seg")) n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)

private noncomputable def canonical_solver_partial_solve_wit_2_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 200000)) (PreH3 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "x" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ (SegmentAllocationSize (n * sizeof("Seg")) n) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 200000)) (PreH5 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (b_data)))) -> ((1 <= (Znth i b_data (0 : Int))) ∧ ((Znth i b_data (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "x" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
|--
  “ (SegmentAllocationSize (n * sizeof("Seg")) n) ”
)


theorem proof_of_solver_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_partial_solve_wit_2_pure := by
  change canonical_solver_partial_solve_wit_2_pure
  unfold canonical_solver_partial_solve_wit_2_pure
  left
  intro values b_data n a b H1 H2 H3 H4 H5 H6
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have halloc:SegmentAllocationSize (n*sizeof("Seg")) n:=rfl
  have hp0 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (SegmentAllocationSize (n * sizeof("Seg")) n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)

private noncomputable def canonical_solver_partial_solve_wit_11_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= (999999999 * n))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH12 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  “ (ny <= n) ” &&
  “ ((0 : Int) <= ny) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (base <= 9223372036854775807)) (PreH2 : (base >= (-9223372036854775808))) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : ((0 : Int) <= base)) (PreH21 : (base <= (999999999 * n))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best)) (PreH25 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH26 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
|--
  “ ((0 : Int) <= ny) ” &&
  “ (ny <= n) ”
)


theorem proof_of_solver_partial_solve_wit_11_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_partial_solve_wit_11_pure := by
  change canonical_solver_partial_solve_wit_11_pure
  unfold canonical_solver_partial_solve_wit_11_pure
  left
  intro values b_data n a b increasing_after decreasing_after base best nx ny p_p_v q_p_v x y H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hextract:
    ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** (SegArray.full y ny decreasing_after)
  ** (SegArray.undef_full (y + (ny * sizeof("Seg"))) (n - ny))
    |-- “0≤n-ny”:=by
    sep_apply (undef_nonneg (y+ny*sizeof("Seg")) (n-ny))
    entailer!
  have hnonneg:0≤n-ny:=hextract state hh
  have hlen_nonneg:=Zlength_nonneg decreasing_after
  have hp0 : (((@Zlength (Int × Int)) (decreasing_after)) = ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (ny <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) <= ny) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)

private noncomputable def canonical_solver_partial_solve_wit_12_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (base = (PairDistanceSum (values) (b_data)))) (PreH6 : ((0 : Int) <= base)) (PreH7 : (base <= (999999999 * n))) (PreH8 : ((0 : Int) <= best)) (PreH9 : (best <= 1000000000)) (PreH10 : (SwappingOverlapMaximum values b_data best)) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH12 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH13 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ (nx <= n) ” &&
  “ ((0 : Int) <= nx) ”
) ∨
(
forall (values : (List Int)) (b_data : (List Int)) (n : Int) (a : Int) (b : Int) (increasing_after : (List (Int × Int))) (decreasing_after : (List (Int × Int))) (base : Int) (best : Int) (nx : Int) (ny : Int) (p_p_v : Int) (q_p_v : Int) (x : Int) (y : Int) ,
forall (PreH1 : (base <= 9223372036854775807)) (PreH2 : (base >= (-9223372036854775808))) (PreH3 : (q_p_v <= INT_MAX)) (PreH4 : (p_p_v <= INT_MAX)) (PreH5 : (ny <= INT_MAX)) (PreH6 : (nx <= INT_MAX)) (PreH7 : (best <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (q_p_v >= INT_MIN)) (PreH10 : (p_p_v >= INT_MIN)) (PreH11 : (ny >= INT_MIN)) (PreH12 : (nx >= INT_MIN)) (PreH13 : (best >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength Int) (values)))) (PreH16 : (((@Zlength Int) (b_data)) = ((@Zlength Int) (values)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (base = (PairDistanceSum (values) (b_data)))) (PreH20 : ((0 : Int) <= base)) (PreH21 : (base <= (999999999 * n))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 1000000000)) (PreH24 : (SwappingOverlapMaximum values b_data best)) (PreH25 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.Spec  values b_data (base - (2 * best)))) (PreH26 : (((@Zlength (Int × Int)) (increasing_after)) = nx)) (PreH27 : (((@Zlength (Int × Int)) (decreasing_after)) = ny)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
|--
  “ ((0 : Int) <= nx) ” &&
  “ (nx <= n) ”
)


theorem proof_of_solver_partial_solve_wit_12_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_goal.solver_partial_solve_wit_12_pure := by
  change canonical_solver_partial_solve_wit_12_pure
  unfold canonical_solver_partial_solve_wit_12_pure
  left
  intro values b_data n a b increasing_after values_2 base best nx ny p_p_v q_p_v x y H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro state hh
  have hextract:
    ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "nx" ) )) # Int |-> (nx))
  ** ((( &( "ny" ) )) # Int |-> (ny))
  ** ((( &( "p" ) )) # Int |-> (p_p_v))
  ** ((( &( "q" ) )) # Int |-> (q_p_v))
  ** (intArray.full a n values)
  ** (intArray.full b n b_data)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** (SegArray.full x nx increasing_after)
  ** (SegArray.undef_full (x + (nx * sizeof("Seg"))) (n - nx))
  ** ((( &( "y" ) )) # Ptr |-> (y))
    |-- “0≤n-nx”:=by
    sep_apply (undef_nonneg (x+nx*sizeof("Seg")) (n-nx))
    entailer!
  have hnonneg:0≤n-nx:=hextract state hh
  have hlen_nonneg:=Zlength_nonneg increasing_after
  have hp0 : (((@Zlength (Int × Int)) (increasing_after)) = nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp1 : (nx <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  have hp2 : ((0 : Int) <= nx) := by
    first | assumption | rfl | omega | (solve | simp only[Zlength_app,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];omega)
  repeat' (first | assumption | apply And.intro)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_proof_manual
