import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩


open SimpleC.stdlib.string_lib
set_option maxRecDepth 4000
set_option linter.unusedVariables false

private theorem states_bound (text : List Int) (ops : List (Int×Int)) (states : List (List Int)) (i : Int)
    (hs : CopyPasteStates text ops states) (ht : Zlength text≤200000) (ho : Zlength ops≤40)
    (hi : 0≤i ∧ i≤Zlength ops) : Zlength (Znth i states [])≤219902325555200000 := by
  have he : ((i.toNat:Nat):Int)=i := by omega
  have h := states_length_nat text ops states hs i.toNat (by omega)
  rw [he] at h
  have hp : (2:Int)^i.toNat≤(2:Int)^40 := pow_le_pow_right₀ (by omega) (by omega)
  have hz := Zlength_nonneg text
  norm_num at hp
  nlinarith

private noncomputable def canonical_solver_safety_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
|--
  “ ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
|--
  “ ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))) ”
)

theorem proof_of_solver_safety_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_safety_wit_2 := by
  change canonical_solver_safety_wit_2
  unfold canonical_solver_safety_wit_2
  right
  intro text ops queries_data lefts rights s c l r q queries answers states before_data i length __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hh
  have hi : 0≤i ∧ i<Zlength ops := by omega
  have hlen := PreH10.1
  obtain ⟨hl,hr,hn⟩ := PreH10.2.2 i hi
  have hop := PreH15 i (by omega)
  rw [Znth_indep ops i __default (0,0) hi] at hop
  rw [Znth_indep states i __default_2 [] (by omega)] at PreH18
  change length≤219902325555200000 at PreH20
  constructor
  · change ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) <= 9223372036854775807)
    try simp only [Int.sub_zero]
    omega
  · change ((-9223372036854775808) <= (length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)))
    try simp only [Int.sub_zero]
    omega

private noncomputable def canonical_solver_safety_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
|--
  “ ((((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
|--
  “ ((((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) ”
)

theorem proof_of_solver_safety_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_safety_wit_3 := by
  change canonical_solver_safety_wit_3
  unfold canonical_solver_safety_wit_3
  right
  intro text ops queries_data lefts rights s c l r q queries answers states before_data i length __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hh
  have hi : 0≤i ∧ i<Zlength ops := by omega
  have hlen := PreH10.1
  obtain ⟨hl,hr,hn⟩ := PreH10.2.2 i hi
  have hop := PreH15 i (by omega)
  rw [Znth_indep ops i __default (0,0) hi] at hop
  rw [Znth_indep states i __default_2 [] (by omega)] at PreH18
  change length≤219902325555200000 at PreH20
  constructor
  · change ((((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1) <= 9223372036854775807)
    try simp only [Int.sub_zero]
    omega
  · change ((-9223372036854775808) <= (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))
    try simp only [Int.sub_zero]
    omega

private noncomputable def canonical_solver_safety_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
|--
  “ (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
|--
  “ (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_safety_wit_4 := by
  change canonical_solver_safety_wit_4
  unfold canonical_solver_safety_wit_4
  right
  intro text ops queries_data lefts rights s c l r q queries answers states before_data i length __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hh
  have hi : 0≤i ∧ i<Zlength ops := by omega
  have hlen := PreH10.1
  obtain ⟨hl,hr,hn⟩ := PreH10.2.2 i hi
  have hop := PreH15 i (by omega)
  rw [Znth_indep ops i __default (0,0) hi] at hop
  rw [Znth_indep states i __default_2 [] (by omega)] at PreH18
  change length≤219902325555200000 at PreH20
  constructor
  · change (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) <= 9223372036854775807)
    try simp only [Int.sub_zero]
    omega
  · change ((-9223372036854775808) <= ((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))))
    try simp only [Int.sub_zero]
    omega

private noncomputable def canonical_solver_safety_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ”
)

theorem proof_of_solver_safety_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_safety_wit_12 := by
  change canonical_solver_safety_wit_12
  unfold canonical_solver_safety_wit_12
  right
  intro text ops queries_data lefts rights s c l r q queries answers states before_data out length z i k __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 state hh
  have hi : 0≤i ∧ i<Zlength ops := by omega
  obtain ⟨hl,hr,hn⟩ := PreH11.2.2 i hi
  have hop := PreH16 i (by omega)
  rw [Znth_indep ops i __default (0,0) hi] at hop
  have hbefore := PreH17.2 i (by omega)
  have hbound := states_bound text ops states i PreH11 PreH4 PreH6 (by omega)
  have hnlen := Zlength_nonneg (Znth i states [])
  change k≤219902325555200000 at PreH26
  constructor
  · change (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1) <= 9223372036854775807)
    try simp only [Int.sub_zero]
    omega
  · change ((-9223372036854775808) <= ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1))
    try simp only [Int.sub_zero]
    omega

private noncomputable def canonical_solver_safety_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int)))) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_safety_wit_13 := by
  change canonical_solver_safety_wit_13
  unfold canonical_solver_safety_wit_13
  right
  intro text ops queries_data lefts rights s c l r q queries answers states before_data out length z i k __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 state hh
  have hi : 0≤i ∧ i<Zlength ops := by omega
  obtain ⟨hl,hr,hn⟩ := PreH11.2.2 i hi
  have hop := PreH16 i (by omega)
  rw [Znth_indep ops i __default (0,0) hi] at hop
  have hbefore := PreH17.2 i (by omega)
  have hbound := states_bound text ops states i PreH11 PreH4 PreH6 (by omega)
  have hnlen := Zlength_nonneg (Znth i states [])
  change k≤219902325555200000 at PreH26
  constructor
  · change ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) <= 9223372036854775807)
    try simp only [Int.sub_zero]
    omega
  · change ((-9223372036854775808) <= (((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))))
    try simp only [Int.sub_zero]
    omega

private noncomputable def canonical_solver_safety_wit_14 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (((Znth i lefts (0 : Int)) + k) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i lefts (0 : Int)) + k)) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ((( &( "length" ) )) # Int64 |-> (length))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  “ (((Znth i lefts (0 : Int)) + k) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i lefts (0 : Int)) + k)) ”
)

theorem proof_of_solver_safety_wit_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_safety_wit_14 := by
  change canonical_solver_safety_wit_14
  unfold canonical_solver_safety_wit_14
  right
  intro text ops queries_data lefts rights s c l r q queries answers states before_data out length z i k __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 state hh
  have hi : 0≤i ∧ i<Zlength ops := by omega
  obtain ⟨hl,hr,hn⟩ := PreH11.2.2 i hi
  have hop := PreH16 i (by omega)
  rw [Znth_indep ops i __default (0,0) hi] at hop
  have hbefore := PreH17.2 i (by omega)
  have hbound := states_bound text ops states i PreH11 PreH4 PreH6 (by omega)
  have hnlen := Zlength_nonneg (Znth i states [])
  change k≤219902325555200000 at PreH26
  constructor
  · change (((Znth i lefts (0 : Int)) + k) <= 9223372036854775807)
    try simp only [Int.sub_zero]
    omega
  · change ((-9223372036854775808) <= ((Znth i lefts (0 : Int)) + k))
    try simp only [Int.sub_zero]
    omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (text)))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.undef_full ( &( "before" ) ) 40)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
|--
  EX states : (List (List Int)), EX before_data : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (retval = ((@Zlength Int) ((Znth (0 : Int) states __default_2)))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= (200000 * (Z.pow (2) (40)))) ” &&
  “ (StateLengthsPrefix states (0 : Int) before_data) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) (0 : Int) before_data)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) (0 : Int) 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (retval = ( SimpleC.stdlib.string_lib.string_length  (text)))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  TT && emp 
|--
  EX states : (List (List Int)),
  “ (CopyPasteStates text ops states) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) = ((@Zlength Int) ((Znth (0 : Int) states __default_2)))) ” &&
  “ (1 <= ( SimpleC.stdlib.string_lib.string_length  (text))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) <= (200000 * (Z.pow (2) (40)))) ” &&
  “ (StateLengthsPrefix states (0 : Int) (@List.nil Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro text ops queries_data lefts rights c q retval __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 state hh
  obtain ⟨states,hs,hq⟩ := PreH9.2.2.2.2
  have hlen := hs.1
  have he := Znth_indep states 0 __default_2 [] (by omega)
  rw [hs.2.1] at he
  have hz : StateLengthsPrefix states 0 [] := ⟨rfl,by intro j hj;omega⟩
  refine ⟨states,hs,?_,?_,?_,?_,?_,hz,hh.2⟩
  · exact Int.le_refl 0
  · exact Zlength_nonneg ops
  · change Zlength text=Zlength (Znth 0 states __default_2);rw [he]
  · exact PreH2
  · change Zlength text≤219902325555200000;omega

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) (before_data ++ (length :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= c) ” &&
  “ ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) = ((@Zlength Int) ((Znth (i + 1) states_2 __default_2)))) ” &&
  “ (1 <= (length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))) ” &&
  “ ((length + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) <= (200000 * (Z.pow (2) (40)))) ” &&
  “ (StateLengthsPrefix states_2 (i + 1) before_data_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) (i + 1) before_data_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) (i + 1) 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ ((((@Zlength Int) ((Znth i states __default_2))) + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) = ((@Zlength Int) ((Znth (i + 1) states_2 __default_2)))) ” &&
  “ (1 <= (((@Zlength Int) ((Znth i states __default_2))) + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1))) ” &&
  “ ((((@Zlength Int) ((Znth i states __default_2))) + (((Znth i rights (0 : Int)) - (Znth i lefts (0 : Int))) + 1)) <= (200000 * (Z.pow (2) (40)))) ” &&
  “ (StateLengthsPrefix states_2 (i + 1) (before_data ++ (((@Zlength Int) ((Znth i states __default_2))) :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro text ops queries_data lefts rights c q states before_data i length __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hh
  have hi : 0≤i ∧ i<Zlength ops := by omega
  have hstateslen := PreH10.1
  obtain ⟨hl,hr,hn⟩ := PreH10.2.2 i hi
  have hop := PreH15 i (by omega)
  rw [Znth_indep ops i __default (0,0) hi] at hop
  have hstate := Znth_indep states i __default_2 [] (by omega)
  have hnext := Znth_indep states (i+1) __default_2 [] (by omega)
  have hnew : Zlength (Znth i states __default_2)+(Znth i rights 0-Znth i lefts 0+1)=Zlength (Znth (i+1) states __default_2) := by
    rw [hstate,hnext,hn]
    unfold CopyPasteStep
    rw [Zlength_app]
    have hsublen : Zlength (sublist ((Znth i ops (0,0)).1-1) (Znth i ops (0,0)).2 (Znth i states []))=(Znth i ops (0,0)).2-((Znth i ops (0,0)).1-1) := ListLib.Zlength_sublist _ _ _ (by omega) hr
    rw [hsublen];omega
  have hbound := states_bound text ops states (i+1) PreH10 PreH3 PreH5 (by omega)
  rw [←hnext,←hnew] at hbound
  have hprefix := lengths_prefix_snoc states i before_data (Zlength (Znth i states __default_2)) PreH16 PreH21 (by rw [hstate])
  refine ⟨states,PreH10,?_,?_,hnew,?_,hbound,hprefix,hh.2⟩
  · change 0≤i+1;omega
  · change i+1≤Zlength ops;omega
  · change 1≤Zlength (Znth i states __default_2)+(Znth i rights 0-Znth i lefts 0+1);omega

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) i before_data)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) i 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (AnswerPrefix text ops queries_data (0 : Int) out) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) (0 : Int) out)
  ** (naive_C_Rules.CharArray.undef_seg answers (0 : Int) q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (i : Int) (length : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i >= c)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Int) ((Znth i states __default_2))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40))))) (PreH21 : (StateLengthsPrefix states i before_data)) ,
  (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) i before_data)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (AnswerPrefix text ops queries_data (0 : Int) (@List.nil Int)) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro text ops queries_data lefts rights c q states before_data i length __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hh
  have hi : i=c := by omega
  subst i
  have hz : AnswerPrefix text ops queries_data 0 [] := ⟨by omega,rfl,by intro j hj;omega⟩
  exact ⟨states,before_data,PreH2,PreH3,PreH4,PreH5,PreH6,PreH7,PreH8,PreH9,PreH10,PreH11,PreH12,PreH13,PreH14,PreH15,PreH21,PreH18,Int.le_refl 0,by change 0≤q;omega,hz,hh⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) ,
  (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out_2) ” &&
  “ ((-1) <= (c - 1)) ” &&
  “ ((c - 1) < c) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (c - 1) (Znth z queries_data (0 : Int))) ” &&
  “ (1 <= (Znth z queries_data (0 : Int))) ” &&
  “ ((Znth z queries_data (0 : Int)) <= (200000 * (Z.pow (2) (40)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out_2)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (StateLengthsPrefix states_2 ((@Zlength (Int × Int)) (ops)) before_data) ” &&
  “ (((@Zlength Int) ((Znth c states __default_2))) = ((@Zlength Int) ((Znth ((@Zlength (Int × Int)) (ops)) states_2 __default_2)))) ” &&
  “ ((-1) <= (((@Zlength (Int × Int)) (ops)) - 1)) ” &&
  “ ((((@Zlength (Int × Int)) (ops)) - 1) < ((@Zlength (Int × Int)) (ops))) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (((@Zlength (Int × Int)) (ops)) - 1) (Znth z queries_data (0 : Int))) ” &&
  “ (1 <= (Znth z queries_data (0 : Int))) ” &&
  “ ((Znth z queries_data (0 : Int)) <= (200000 * (Z.pow (2) (40)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro text ops queries_data lefts rights c q states before_data out length z __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hh
  have hb := backtrack_start text ops queries_data states z PreH9 PreH10 (by omega)
  have hp : StateLengthsPrefix states (Zlength ops) before_data := by rw [←PreH11];exact PreH16
  have he : Zlength (Znth c states __default_2)=Zlength (Znth (Zlength ops) states __default_2) := by rw [PreH11]
  exact ⟨states,PreH10,hp,he,by change -1≤Zlength ops-1;omega,by change Zlength ops-1<Zlength ops;omega,hb.1,hb.2.1,hb.2.2,hh.2⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z < q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) (PreH21 : ((-1) <= i)) (PreH22 : (i < c)) (PreH23 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH24 : (1 <= k)) (PreH25 : (k <= (200000 * (Z.pow (2) (40))))) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out_2) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (text))) ” &&
  “ (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out_2)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z < q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) (PreH21 : ((-1) <= i)) (PreH22 : (i < c)) (PreH23 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH24 : (1 <= k)) (PreH25 : (k <= (200000 * (Z.pow (2) (40))))) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (StateLengthsPrefix states_2 ((@Zlength (Int × Int)) (ops)) before_data) ” &&
  “ (((@Zlength Int) ((Znth c states __default_2))) = ((@Zlength Int) ((Znth ((@Zlength (Int × Int)) (ops)) states_2 __default_2)))) ” &&
  “ (k <= ((@Zlength Int) (text))) ” &&
  “ (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro text ops queries_data lefts rights c q states before_data out length z i k __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 state hh
  have hb := backtrack_finish text ops states (Znth z queries_data 0) i k PreH10 PreH23 PreH1
  have hp : StateLengthsPrefix states (Zlength ops) before_data := by rw [←PreH11];exact PreH16
  have he : Zlength (Znth c states __default_2)=Zlength (Znth (Zlength ops) states __default_2) := by rw [PreH11]
  exact ⟨states,PreH10,hp,he,hb.1.2,hb.2,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out_2) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < c) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (i - 1) ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ” &&
  “ (1 <= ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ” &&
  “ (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1) <= (200000 * (Z.pow (2) (40)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out_2)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k > (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (StateLengthsPrefix states_2 ((@Zlength (Int × Int)) (ops)) before_data) ” &&
  “ (((@Zlength Int) ((Znth c states __default_2))) = ((@Zlength Int) ((Znth ((@Zlength (Int × Int)) (ops)) states_2 __default_2)))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < ((@Zlength (Int × Int)) (ops))) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (i - 1) ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ” &&
  “ (1 <= ((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1)) ” &&
  “ (((((Znth i lefts (0 : Int)) + k) - (Znth (i - (0 : Int)) before_data (0 : Int))) - 1) <= (200000 * (Z.pow (2) (40)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_entail_wit_6_1 := by
  change canonical_solver_entail_wit_6_1
  unfold canonical_solver_entail_wit_6_1
  right
  intro text ops queries_data lefts rights c q states before_data out length z i k __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 state hh
  have hi : 0≤i ∧ i<Zlength ops := by omega
  have hbefore := PreH17.2 i (by omega)
  have hleft := (PreH16 i (by omega)).1
  rw [Znth_indep ops i __default (0,0) hi] at hleft
  simp only [Int.sub_zero] at PreH1
  have hb := backtrack_right text ops states (Znth z queries_data 0) i k PreH11 PreH24 hi (by omega)
  rw [hleft,←hbefore] at hb
  have hk := hb.2.2.1
  rw [show i-1+1=i by omega] at hk
  have hbound := states_bound text ops states i PreH11 PreH4 PreH6 (by omega)
  have hp : StateLengthsPrefix states (Zlength ops) before_data := by rw [←PreH12];exact PreH17
  have he : Zlength (Znth c states __default_2)=Zlength (Znth (Zlength ops) states __default_2) := by rw [PreH12]
  refine ⟨states,PreH11,hp,he,?_,?_,?_,?_,?_,hh.2⟩
  · change -1≤i-1;omega
  · change i-1<Zlength ops;omega
  · simpa only [Int.sub_zero] using hb
  · change 1≤Znth i lefts 0+k-Znth (i-0) before_data 0-1;simp only [Int.sub_zero];omega
  · change Znth i lefts 0+k-Znth (i-0) before_data 0-1≤219902325555200000;simp only [Int.sub_zero];omega

private noncomputable def canonical_solver_entail_wit_6_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k <= (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= z) ” &&
  “ (z < q) ” &&
  “ (AnswerPrefix text ops queries_data z out_2) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < c) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (i - 1) k) ” &&
  “ (1 <= k) ” &&
  “ (k <= (200000 * (Z.pow (2) (40)))) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out_2)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (i : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (k <= (Znth (i - (0 : Int)) before_data (0 : Int)))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH6 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Int) (queries_data)))) (PreH8 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH10 : (Pre text ops queries_data)) (PreH11 : (CopyPasteStates text ops states)) (PreH12 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH13 : (q = ((@Zlength Int) (queries_data)))) (PreH14 : (((@Zlength Int) (lefts)) = c)) (PreH15 : (((@Zlength Int) (rights)) = c)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH17 : (StateLengthsPrefix states c before_data)) (PreH18 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH19 : ((0 : Int) <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out)) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data (0 : Int)) i k)) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40))))) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (StateLengthsPrefix states_2 ((@Zlength (Int × Int)) (ops)) before_data) ” &&
  “ (((@Zlength Int) ((Znth c states __default_2))) = ((@Zlength Int) ((Znth ((@Zlength (Int × Int)) (ops)) states_2 __default_2)))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < ((@Zlength (Int × Int)) (ops))) ” &&
  “ (BacktrackedPosition states_2 (Znth z queries_data (0 : Int)) (i - 1) k) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_entail_wit_6_2 := by
  change canonical_solver_entail_wit_6_2
  unfold canonical_solver_entail_wit_6_2
  right
  intro text ops queries_data lefts rights c q states before_data out length z i k __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 state hh
  have hi : 0≤i ∧ i<Zlength ops := by omega
  have hbefore := PreH17.2 i (by omega)
  simp only [Int.sub_zero] at PreH1
  have hb := backtrack_left text ops states (Znth z queries_data 0) i k PreH11 PreH24 hi (by omega)
  have hp : StateLengthsPrefix states (Zlength ops) before_data := by rw [←PreH12];exact PreH17
  have he : Zlength (Znth c states __default_2)=Zlength (Znth (Zlength ops) states __default_2) := by rw [PreH12]
  exact ⟨states,PreH11,hp,he,by change -1≤i-1;omega,by change i-1<Zlength ops;omega,hb,hh.2⟩

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (CopyPasteStates text ops states)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH15 : (StateLengthsPrefix states c before_data)) (PreH16 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out)) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Int) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int)))) ,
  (naive_C_Rules.CharArray.seg answers (0 : Int) (z + 1) (out ++ ((Znth (k - 1) ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_seg answers (z + 1) q)
  ** (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX before_data_2 : (List Int), EX out_2 : (List Int),
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (ops))) ” &&
  “ (((@Zlength (Int × Int)) (ops)) <= 40) ” &&
  “ (1 <= ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (queries_data)) <= 10000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122))) ” &&
  “ (Pre text ops queries_data) ” &&
  “ (CopyPasteStates text ops states_2) ” &&
  “ (c = ((@Zlength (Int × Int)) (ops))) ” &&
  “ (q = ((@Zlength Int) (queries_data))) ” &&
  “ (((@Zlength Int) (lefts)) = c) ” &&
  “ (((@Zlength Int) (rights)) = c) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int))))) ” &&
  “ (StateLengthsPrefix states_2 c before_data_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ((0 : Int) <= (z + 1)) ” &&
  “ ((z + 1) <= q) ” &&
  “ (AnswerPrefix text ops queries_data (z + 1) out_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) (z + 1) out_2)
  ** (naive_C_Rules.CharArray.undef_seg answers (z + 1) q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) (k : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (CopyPasteStates text ops states)) (PreH10 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH11 : (q = ((@Zlength Int) (queries_data)))) (PreH12 : (((@Zlength Int) (lefts)) = c)) (PreH13 : (((@Zlength Int) (rights)) = c)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH15 : (StateLengthsPrefix states c before_data)) (PreH16 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH17 : ((0 : Int) <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out)) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Int) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data (0 : Int)) (Znth (k - 1) text (0 : Int)))) ,
  TT && emp 
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (StateLengthsPrefix states_2 ((@Zlength (Int × Int)) (ops)) before_data) ” &&
  “ (((@Zlength Int) ((Znth c states __default_2))) = ((@Zlength Int) ((Znth ((@Zlength (Int × Int)) (ops)) states_2 __default_2)))) ” &&
  “ ((0 : Int) <= (z + 1)) ” &&
  “ ((z + 1) <= ((@Zlength Int) (queries_data))) ” &&
  “ (AnswerPrefix text ops queries_data (z + 1) (out ++ ((Znth (k - 1) ( SimpleC.stdlib.string_lib.c_string  (text)) (0 : Int)) :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro text ops queries_data lefts rights c q states before_data out length z k __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 state hh
  have hr : Znth (k-1) (SimpleC.stdlib.string_lib.c_string text) 0=Znth (k-1) text 0 := nth_app_left text [0] 0 (k-1) (by omega)
  have ha : FinalCharacter text ops (Znth z queries_data 0) (Znth (k-1) (SimpleC.stdlib.string_lib.c_string text) 0) := by rw [hr];exact PreH22
  have hb := answers_prefix_snoc text ops queries_data z out _ PreH19 (by omega) ha
  have hp : StateLengthsPrefix states (Zlength ops) before_data := by rw [←PreH10];exact PreH15
  have he : Zlength (Znth c states __default_2)=Zlength (Znth (Zlength ops) states __default_2) := by rw [PreH10]
  exact ⟨states,PreH9,hp,he,by change 0≤z+1;omega,by change z+1≤Zlength queries_data;omega,hb,hh.2⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (z >= q)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) ,
  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.seg answers (0 : Int) z out)
  ** (naive_C_Rules.CharArray.undef_seg answers z q)
  ** (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)), EX out_2 : (List Int),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib.Spec  text ops queries_data out_2) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.full answers q out_2)
  ** (naive_C_Rules.Int64Array.undef_full ( &( "before" ) ) 40)
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (c : Int) (q : Int) (states : (List (List Int))) (before_data : (List Int)) (out : (List Int)) (length : Int) (z : Int) ,
forall (__default : (Int × Int)),
forall (__default_2 : (List Int)),
forall (PreH1 : (z >= q)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH5 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Int) (queries_data)))) (PreH7 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> ((97 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 122)))) (PreH9 : (Pre text ops queries_data)) (PreH10 : (CopyPasteStates text ops states)) (PreH11 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH12 : (q = ((@Zlength Int) (queries_data)))) (PreH13 : (((@Zlength Int) (lefts)) = c)) (PreH14 : (((@Zlength Int) (rights)) = c)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < c)) -> ((((@Prod.fst Int Int) ((Znth j ops __default))) = (Znth j lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j ops __default))) = (Znth j rights (0 : Int)))))) (PreH16 : (StateLengthsPrefix states c before_data)) (PreH17 : (length = ((@Zlength Int) ((Znth c states __default_2))))) (PreH18 : ((0 : Int) <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out)) ,
  (naive_C_Rules.Int64Array.seg ( &( "before" ) ) (0 : Int) c before_data)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "before" ) ) c 40)
|--
  EX states_2 : (List (List Int)),
  “ (CopyPasteStates text ops states_2) ” &&
  “ (length = ((@Zlength Int) ((Znth c states_2 __default_2)))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib.Spec  text ops queries_data out) ”
  &&  (naive_C_Rules.Int64Array.undef_full ( &( "before" ) ) 40)
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro text ops queries_data lefts rights c q states before_data out length z __default __default_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hh
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  have hz : z=Zlength queries_data := by omega
  rw [hz] at PreH20
  have hs := answers_prefix_complete text ops queries_data out PreH20
  have hsp : naive_C_Rules.Int64Array.seg (&("before")) 0 c before_data ** naive_C_Rules.Int64Array.undef_seg (&("before")) c 40 |-- naive_C_Rules.Int64Array.undef_full (&("before")) 40 := by
    sep_apply (naive_C_Rules.Int64Array.seg_to_undef_seg (&("before")) 0 c before_data)
    sep_apply (naive_C_Rules.Int64Array.undef_seg_merge_to_undef_full (&("before")) 0 c 40 (by omega))
    simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
    entailer!
  exact ⟨states,PreH10,PreH17,hs,hsp state hh⟩

private noncomputable def canonical_solver_partial_solve_wit_1_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH4 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Int) (queries_data)))) (PreH6 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH8 : (Pre text ops queries_data)) (PreH9 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH10 : (q = ((@Zlength Int) (queries_data)))) (PreH11 : (((@Zlength Int) (lefts)) = c)) (PreH12 : (((@Zlength Int) (rights)) = c)) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  ((( &( "length" ) )) # Int64 |->_)
  ** (naive_C_Rules.Int64Array.undef_full ( &( "before" ) ) 40)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** ( SimpleC.stdlib.string_lib.store_string  s text)
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) < INT_MAX) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  text) ”
) ∨
(
forall (text : (List Int)) (ops : (List (Int × Int))) (queries_data : (List Int)) (lefts : (List Int)) (rights : (List Int)) (s : Int) (c : Int) (l : Int) (r : Int) (q : Int) (queries : Int) (answers : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (q <= INT_MAX)) (PreH2 : (c <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (c >= INT_MIN)) (PreH5 : (1 <= ((@Zlength Int) (text)))) (PreH6 : (((@Zlength Int) (text)) <= 200000)) (PreH7 : (1 <= ((@Zlength (Int × Int)) (ops)))) (PreH8 : (((@Zlength (Int × Int)) (ops)) <= 40)) (PreH9 : (1 <= ((@Zlength Int) (queries_data)))) (PreH10 : (((@Zlength Int) (queries_data)) <= 10000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH12 : (Pre text ops queries_data)) (PreH13 : (c = ((@Zlength (Int × Int)) (ops)))) (PreH14 : (q = ((@Zlength Int) (queries_data)))) (PreH15 : (((@Zlength Int) (lefts)) = c)) (PreH16 : (((@Zlength Int) (rights)) = c)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((((@Prod.fst Int Int) ((Znth i ops __default))) = (Znth i lefts (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i ops __default))) = (Znth i rights (0 : Int)))))) ,
  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (text)) + 1) ( SimpleC.stdlib.string_lib.c_string  (text)))
  ** ((( &( "length" ) )) # Int64 |->_)
  ** (naive_C_Rules.Int64Array.undef_full ( &( "before" ) ) 40)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "l" ) )) # Ptr |-> (l))
  ** ((( &( "r" ) )) # Ptr |-> (r))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "answers" ) )) # Ptr |-> (answers))
  ** (naive_C_Rules.Int64Array.full l c lefts)
  ** (naive_C_Rules.Int64Array.full r c rights)
  ** (naive_C_Rules.Int64Array.full queries q queries_data)
  ** (naive_C_Rules.CharArray.undef_full answers q)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  text) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (text)) < INT_MAX) ”
)

theorem proof_of_solver_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_goal.solver_partial_solve_wit_1_pure := by
  change canonical_solver_partial_solve_wit_1_pure
  unfold canonical_solver_partial_solve_wit_1_pure
  right
  intro text ops queries_data lefts rights s c l r q queries answers __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 state hh
  have hv : valid_string text := by
    constructor <;> intro j hj <;> have h:=PreH11 j hj <;> omega
  have hmax : SimpleC.stdlib.string_lib.string_length text<INT_MAX := by change Zlength text<2147483647;omega
  exact ⟨hv,hmax⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_proof_manual
