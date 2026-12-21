import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_solver_safety_wit_64 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_safety_wit_64 := by
  intro values a n x segment base_products products bitmap i v segments old count j reaches products_buf used
  intro PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  intro _ _
  change j + 1 ≤ 2147483647 ∧ -2147483648 ≤ j + 1
  omega

theorem proof_of_solver_safety_wit_79 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_safety_wit_79 := by
  intro values a n x segment base_products products bitmap i v segments old count reaches products_buf used
  intro PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  intro _ _
  change i + 1 ≤ 2147483647 ∧ -2147483648 ≤ i + 1
  omega




set_option maxRecDepth 4000
set_option linter.unusedVariables false


set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

private noncomputable def canonical_solver_safety_wit_19 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
)

theorem proof_of_solver_safety_wit_19 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_safety_wit_19 := by
  change canonical_solver_safety_wit_19
  unfold canonical_solver_safety_wit_19
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  have hb:=H28 j (by omega)
  have hu:=quot_product_bound x v (Znth j products_before_append 0) (by omega) (by omega) (by assumption)
  have hlo:1 ≤ Znth j products_before_append 0*v:=by nlinarith [hb.1]
  intro state hh
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_solver_safety_wit_20 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
)

theorem proof_of_solver_safety_wit_20 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_safety_wit_20 := by
  change canonical_solver_safety_wit_20
  unfold canonical_solver_safety_wit_20
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  have hb:=H28 j (by omega)
  have hu:=quot_product_bound x v (Znth j products_before_append 0) (by omega) (by omega) (by assumption)
  have hlo:1 ≤ Znth j products_before_append 0*v:=by nlinarith [hb.1]
  intro state hh
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_solver_safety_wit_23 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
)

theorem proof_of_solver_safety_wit_23 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_safety_wit_23 := by
  change canonical_solver_safety_wit_23
  unfold canonical_solver_safety_wit_23
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hb:=H29 j (by omega)
  have hu:=quot_product_bound x v (Znth j products_before_append 0) (by omega) (by omega) (by assumption)
  have hlo:1 ≤ Znth j products_before_append 0*v:=by nlinarith [hb.1]
  intro state hh
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_solver_safety_wit_24 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ”
)

theorem proof_of_solver_safety_wit_24 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_safety_wit_24 := by
  change canonical_solver_safety_wit_24
  unfold canonical_solver_safety_wit_24
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hb:=H29 j (by omega)
  have hu:=quot_product_bound x v (Znth j products_before_append 0) (by omega) (by omega) (by assumption)
  have hlo:1 ≤ Znth j products_before_append 0*v:=by nlinarith [hb.1]
  intro state hh
  constructor
  all_goals change _ ≤ _
  all_goals norm_num only[Int.sub_zero,INT_MAX,INT_MIN]
  all_goals omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  (naive_C_Rules.UCharArray.full retval (x + 1) ((@replace_Znth Int) (1) (1) (((@repeat_Z Int) ((0 : Int)) ((x + 1))))))
  ** (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (naive_C_Rules.IntArray.undef_seg retval_2 1 (x + 1))
  ** (naive_C_Rules.IntArray.full a n values)
|--
  EX products : (List Int), EX bitmap : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((0 : Int) + 1)) ” &&
  “ (1 = ((@Zlength Int) (products))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= x) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (0 : Int) 1 products) ” &&
  “ (ValuableForcedHistory x values (0 : Int) 1 products) ” &&
  “ (ValuableAlignedHistory x values (0 : Int) 1 products) ” &&
  “ (ValuableBitmap x products bitmap) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg retval_2 (0 : Int) 1 products)
  ** (naive_C_Rules.IntArray.undef_seg retval_2 1 (x + 1))
  ** (naive_C_Rules.UCharArray.full retval (x + 1) bitmap)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : (n = ((@Zlength Int) (values)))) ,
  (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  EX products : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((0 : Int) + 1)) ” &&
  “ (1 = ((@Zlength Int) (products))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= x) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (1) (1) (((@repeat_Z Int) ((0 : Int)) ((x + 1))))))) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (0 : Int) 1 products) ” &&
  “ (ValuableForcedHistory x values (0 : Int) 1 products) ” &&
  “ (ValuableAlignedHistory x values (0 : Int) 1 products) ” &&
  “ (ValuableBitmap x products ((@replace_Znth Int) (1) (1) (((@repeat_Z Int) ((0 : Int)) ((x + 1)))))) ”
  &&  (naive_C_Rules.IntArray.seg retval_2 (0 : Int) 1 products)
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro values n x retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  have ha:=aligned_initial x values H5
  have ho:=aligned_to_outer x values 0 1 [1] ha
  have hf:=aligned_to_forced x values 0 1 [1] ha
  obtain ⟨hbl,hbm⟩:=bitmap_initial x H5
  have hpb:∀k,0 ≤ k ∧ k < 1 → 1 ≤ Znth k ([1]:List Int) 0 ∧ Znth k ([1]:List Int) 0 ≤ x:=by
    intro k hk;have he:k=0:=by omega
    subst k;change 1 ≤ (1:Int) ∧ 1 ≤ x;omega
  have hsp :
    (((retval_2 + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
    |-- (naive_C_Rules.IntArray.seg retval_2 (0 : Int) 1 (([1]:List Int))) := by
    try simp only[Int.sub_zero]
    sep_apply (naive_C_Rules.IntArray.seg_single retval_2 0 1)
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (1 <= 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= ((0 : Int) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (1 = ((@Zlength Int) ((([1]:List Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : (1 <= 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (((@Zlength Int) (((@replace_Znth Int) (1) (1) (((@repeat_Z Int) ((0 : Int)) ((x + 1))))))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k (([1]:List Int)) (0 : Int))) ∧ ((Znth k (([1]:List Int)) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (ValuableOuterState x values (0 : Int) 1 (([1]:List Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (ValuableForcedHistory x values (0 : Int) 1 (([1]:List Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (ValuableAlignedHistory x values (0 : Int) 1 (([1]:List Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (ValuableBitmap x (([1]:List Int)) ((@replace_Znth Int) (1) (1) (((@repeat_Z Int) ((0 : Int)) ((x + 1)))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨([1]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) = (0 : Int))) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  EX segment : (List Int), EX base_products : (List Int), EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) ” &&
  “ (1 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= x) ” &&
  “ ((Z.rem x (Znth i values (0 : Int))) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (count = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (count) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment (Znth i values (0 : Int)) base_products (0 : Int) products_2 (0 : Int)) ” &&
  “ (ValuableBitmap x products_2 bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_2)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) = (0 : Int))) ,
  TT && emp 
|--
  EX segment : (List Int),
  “ (1 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= x) ” &&
  “ (((@Zlength Int) (products)) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (products))) (products))))) ” &&
  “ (((@Zlength Int) (products)) <= ((@Zlength Int) (products))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (products))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (products))) (products))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (products))) (products))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (products))) (products))) ” &&
  “ (ValuableClosureState x segment (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (products))) (products)) (0 : Int) products (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  left
  intro values a n x products bitmap i segments count products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have hv:=H7 i (by omega)
  have hvx:=remainder_divisor_bound x (Znth i values 0) (by omega) (by omega) H22
  obtain ⟨starts,hcuts,hreach⟩:=H18
  have ho:ValuableOuterState x values i segments products:=⟨starts,hcuts,hreach⟩
  let seg:=sublist (Znth (Zlength starts-1) starts 0) i values
  have hc:=closure_initial x seg (Znth i values 0) products hreach
  have he:products=sublist 0 count products:=by rw[sublist_self products count (by omega)]
  have hsp :
    (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : ((Znth i values (0 : Int)) <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x (Znth i values (0 : Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (count = ((@Zlength Int) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((products) = ((@sublist Int) ((0 : Int)) (count) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (count <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((0 : Int) <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (count = ((@Zlength Int) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : ((0 : Int) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products) (0 : Int))) ∧ ((Znth k (products) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (seg) (Znth i values (0 : Int)) (products) (0 : Int) (products) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x (products) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨seg,products,products,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  (“ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap))
  ||
  (EX segment_2 : (List Int), EX base_products_2 : (List Int), EX bitmap_2 : (List Int), EX i_2 : Int, EX v_2 : Int, EX segments_2 : Int, EX old_2 : Int, EX count_2 : Int, EX j_2 : Int, EX reaches_2 : Int, EX products_buf_2 : Int, EX used_2 : Int,
  “ (1 <= ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)) ” &&
  “ (((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2) <= x) ” &&
  “ (reaches_2 <= INT_MAX) ” &&
  “ (j_2 <= INT_MAX) ” &&
  “ (count_2 <= INT_MAX) ” &&
  “ (old_2 <= INT_MAX) ” &&
  “ (segments_2 <= INT_MAX) ” &&
  “ (v_2 <= INT_MAX) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches_2 >= INT_MIN) ” &&
  “ (j_2 >= INT_MIN) ” &&
  “ (count_2 >= INT_MIN) ” &&
  “ (old_2 >= INT_MIN) ” &&
  “ (segments_2 >= INT_MIN) ” &&
  “ (v_2 >= INT_MIN) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)) = (0 : Int)) ” &&
  “ ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v_2)) ” &&
  “ (j_2 < old_2) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ (v_2 = (Znth i_2 values (0 : Int))) ” &&
  “ (1 <= v_2) ” &&
  “ (v_2 <= x) ” &&
  “ ((Z.rem x v_2) = (0 : Int)) ” &&
  “ (1 <= segments_2) ” &&
  “ (segments_2 <= (i_2 + 1)) ” &&
  “ (old_2 = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old_2) (products_before_append))) ” &&
  “ (1 <= old_2) ” &&
  “ (old_2 <= count_2) ” &&
  “ (count_2 <= x) ” &&
  “ ((0 : Int) <= j_2) ” &&
  “ (j_2 <= old_2) ” &&
  “ (count_2 = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches_2 = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count_2)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableForcedHistory x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableAlignedHistory x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v_2 base_products_2 j_2 products_before_append reaches_2) ” &&
  “ (ValuableBitmap x products_before_append bitmap_2) ”
  &&  ((( &( "p" ) )) # Int |-> (((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.seg products_buf_2 (0 : Int) count_2 products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "v" ) )) # Int |-> (v_2))
  ** ((( &( "segments" ) )) # Int |-> (segments_2))
  ** ((( &( "old" ) )) # Int |-> (old_2))
  ** ((( &( "count" ) )) # Int |-> (count_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** ((( &( "reaches" ) )) # Int |-> (reaches_2))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf_2))
  ** (naive_C_Rules.IntArray.undef_seg products_buf_2 count_2 (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used_2))
  ** (naive_C_Rules.UCharArray.full used_2 (x + 1) bitmap_2))

theorem proof_of_solver_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_3_1 := by
  change canonical_solver_entail_wit_3_1
  unfold canonical_solver_entail_wit_3_1
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hb:=H29 j (by omega)
  have hu:=quot_product_bound x v (Znth j products_before_append 0) (by omega) (by omega) H2
  have hlo:1 ≤ Znth j products_before_append 0*v:=by nlinarith [hb.1]
  have hsp :
    (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (reaches <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (j <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (count <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (old <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (segments <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (v <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (n <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (reaches >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (j >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : (count >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (old >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (v >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (i >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (n >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : (j < old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp31 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp32 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp33 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp34 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp35 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp36 : (old = ((@Zlength Int) (base_products))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp37 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp38 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp39 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp40 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp41 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp42 : (j <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp43 : (count = ((@Zlength Int) (products_before_append))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp44 : (reaches = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp45 : (((@Zlength Int) (bitmap)) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp47 : (ValuableOuterState x values i segments base_products) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp48 : (ValuableForcedHistory x values i segments base_products) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp49 : (ValuableAlignedHistory x values i segments base_products) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp50 : (ValuableClosureState x segment v base_products j products_before_append reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp51 : (ValuableBitmap x products_before_append bitmap) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  left
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hp31,hp32,hp33,hp34,hp35,hp36,hp37,hp38,hp39,hp40,hp41,hp42,hp43,hp44,hp45,hp46,hp47,hp48,hp49,hp50,hp51,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  (EX segment_2 : (List Int), EX base_products_2 : (List Int), EX bitmap_2 : (List Int), EX i_2 : Int, EX v_2 : Int, EX segments_2 : Int, EX old_2 : Int, EX count_2 : Int, EX j_2 : Int, EX reaches_2 : Int, EX products_buf_2 : Int, EX used_2 : Int,
  “ (1 <= ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)) ” &&
  “ (((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2) <= x) ” &&
  “ (reaches_2 <= INT_MAX) ” &&
  “ (j_2 <= INT_MAX) ” &&
  “ (count_2 <= INT_MAX) ” &&
  “ (old_2 <= INT_MAX) ” &&
  “ (segments_2 <= INT_MAX) ” &&
  “ (v_2 <= INT_MAX) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches_2 >= INT_MIN) ” &&
  “ (j_2 >= INT_MIN) ” &&
  “ (count_2 >= INT_MIN) ” &&
  “ (old_2 >= INT_MIN) ” &&
  “ (segments_2 >= INT_MIN) ” &&
  “ (v_2 >= INT_MIN) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)) = (0 : Int)) ” &&
  “ ((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v_2)) ” &&
  “ (j_2 < old_2) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ (v_2 = (Znth i_2 values (0 : Int))) ” &&
  “ (1 <= v_2) ” &&
  “ (v_2 <= x) ” &&
  “ ((Z.rem x v_2) = (0 : Int)) ” &&
  “ (1 <= segments_2) ” &&
  “ (segments_2 <= (i_2 + 1)) ” &&
  “ (old_2 = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old_2) (products_before_append))) ” &&
  “ (1 <= old_2) ” &&
  “ (old_2 <= count_2) ” &&
  “ (count_2 <= x) ” &&
  “ ((0 : Int) <= j_2) ” &&
  “ (j_2 <= old_2) ” &&
  “ (count_2 = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches_2 = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count_2)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableForcedHistory x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableAlignedHistory x values i_2 segments_2 base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v_2 base_products_2 j_2 products_before_append reaches_2) ” &&
  “ (ValuableBitmap x products_before_append bitmap_2) ”
  &&  ((( &( "p" ) )) # Int |-> (((Znth (j_2 - (0 : Int)) products_before_append (0 : Int)) * v_2)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.seg products_buf_2 (0 : Int) count_2 products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "v" ) )) # Int |-> (v_2))
  ** ((( &( "segments" ) )) # Int |-> (segments_2))
  ** ((( &( "old" ) )) # Int |-> (old_2))
  ** ((( &( "count" ) )) # Int |-> (count_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** ((( &( "reaches" ) )) # Int |-> (reaches_2))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf_2))
  ** (naive_C_Rules.IntArray.undef_seg products_buf_2 count_2 (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used_2))
  ** (naive_C_Rules.UCharArray.full used_2 (x + 1) bitmap_2))
  ||
  (“ (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ” &&
  “ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (j <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (j >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) ” &&
  “ ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) ” &&
  “ (j < old) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= old) ” &&
  “ (count = ((@Zlength Int) (products_before_append))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products) ” &&
  “ (ValuableForcedHistory x values i segments base_products) ” &&
  “ (ValuableAlignedHistory x values i segments base_products) ” &&
  “ (ValuableClosureState x segment v base_products j products_before_append reaches) ” &&
  “ (ValuableBitmap x products_before_append bitmap) ”
  &&  ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap))

theorem proof_of_solver_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_3_2 := by
  change canonical_solver_entail_wit_3_2
  unfold canonical_solver_entail_wit_3_2
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hb:=H29 j (by omega)
  have hu:=quot_product_bound x v (Znth j products_before_append 0) (by omega) (by omega) H2
  have hlo:1 ≤ Znth j products_before_append 0*v:=by nlinarith [hb.1]
  have hsp :
    (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- ((( &( "p" ) )) # Int |-> (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "segments" ) )) # Int |-> (segments))
  ** ((( &( "old" ) )) # Int |-> (old))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "reaches" ) )) # Int |-> (reaches))
  ** (naive_C_Rules.IntArray.full a n values)
  ** ((( &( "products_buf" ) )) # Ptr |-> (products_buf))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** ((( &( "used" ) )) # Ptr |-> (used))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (reaches <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (j <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (count <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (old <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (segments <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (v <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (n <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (reaches >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (j >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : (count >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (old >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (v >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (i >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (n >= INT_MIN) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : (j < old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp31 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp32 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp33 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp34 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp35 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp36 : (old = ((@Zlength Int) (base_products))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp37 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp38 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp39 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp40 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp41 : ((0 : Int) <= j) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp42 : (j <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp43 : (count = ((@Zlength Int) (products_before_append))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp44 : (reaches = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp45 : (((@Zlength Int) (bitmap)) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp46 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp47 : (ValuableOuterState x values i segments base_products) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp48 : (ValuableForcedHistory x values i segments base_products) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp49 : (ValuableAlignedHistory x values i segments base_products) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp50 : (ValuableClosureState x segment v base_products j products_before_append reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp51 : (ValuableBitmap x products_before_append bitmap) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  right
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hp31,hp32,hp33,hp34,hp35,hp36,hp37,hp38,hp39,hp40,hp41,hp42,hp43,hp44,hp45,hp46,hp47,hp48,hp49,hp50,hp51,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products)))) (PreH25 : (reaches = 1)) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products reaches)) (PreH32 : (ValuableBitmap x products bitmap)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products_2))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 old products_2 reaches) ” &&
  “ (ValuableBitmap x products_2 bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_2)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (j >= old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products)))) (PreH25 : (reaches = 1)) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products reaches)) (PreH32 : (ValuableBitmap x products bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products)) ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) products 1) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  left
  intro values a n x segment base_products products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  have hje:j=old:=by omega
  subst j
  have hsp :
    (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : (count = ((@Zlength Int) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : (reaches = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products) (0 : Int))) ∧ ((Znth k (products) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableClosureState x (segment) v (base_products) old (products) reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableBitmap x (products) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products)))) (PreH25 : (reaches = (0 : Int))) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products reaches)) (PreH32 : (ValuableBitmap x products bitmap)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products_2))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 old products_2 reaches) ” &&
  “ (ValuableBitmap x products_2 bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_2)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (j >= old)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (1 <= segments)) (PreH16 : (segments <= (i + 1))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (1 <= old)) (PreH20 : (old <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= old)) (PreH24 : (count = ((@Zlength Int) (products)))) (PreH25 : (reaches = (0 : Int))) (PreH26 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH28 : (ValuableOuterState x values i segments base_products)) (PreH29 : (ValuableForcedHistory x values i segments base_products)) (PreH30 : (ValuableAlignedHistory x values i segments base_products)) (PreH31 : (ValuableClosureState x segment v base_products j products reaches)) (PreH32 : (ValuableBitmap x products bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products)) ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) products (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  left
  intro values a n x segment base_products products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  have hje:j=old:=by omega
  subst j
  have hsp :
    (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : (count = ((@Zlength Int) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : (reaches = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products) (0 : Int))) ∧ ((Znth k (products) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableClosureState x (segment) v (base_products) old (products) reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableBitmap x (products) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= (count + 1)) ” &&
  “ ((count + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ ((count + 1) = ((@Zlength Int) (products))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products 1) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))))) ” &&
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) <= (((@Zlength Int) (products_before_append)) + 1)) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) = ((@Zlength Int) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap)))) = (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (products_before_append)) + 1))) -> ((1 <= (Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int)) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))))) ” &&
  “ (ValuableOuterState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableForcedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableAlignedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableClosureState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))))) (j + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) 1) ” &&
  “ (ValuableBitmap ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_1 := by
  change canonical_solver_entail_wit_6_1
  unfold canonical_solver_entail_wit_6_1
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  have hbr:=base_read base_products products_before_append old j H40 (by omega)
  have hp:1 ≤ (Znth j products_before_append 0*v) ∧ (Znth j products_before_append 0*v) ≤ x:=by constructor <;> assumption
  have hd:∃z,x=(Znth j products_before_append 0*v)*z:=by
    exact ⟨1,by omega⟩
  have hn:=bitmap_zero x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) H2
  have hcl:=closure_append x segment v base_products j products_before_append reaches (Znth j products_before_append 0*v) (by omega) (by rw[hbr]) hp hd hn H53
  have hbm:=bitmap_append x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) (by assumption)
  have hbase:=base_append base_products products_before_append old (Znth j products_before_append 0*v) H40 (by omega)
  rw[if_pos H1] at hcl
  have hbounds:=closure_products_bounds x segment v base_products (j+1) (products_before_append++[(Znth j products_before_append 0*v)]) 1 hcl
  have hlen:=nodup_bounded_length x (products_before_append++[(Znth j products_before_append 0*v)]) (by omega) hcl.2.1 hbounds
  have hpb:∀k,0 ≤ k ∧ k < count+1 → 1 ≤ Znth k ((products_before_append++[(Znth j products_before_append 0*v)]):List Int) 0 ∧ Znth k ((products_before_append++[(Znth j products_before_append 0*v)]):List Int) 0 ≤ x:=by
    intro k hk;apply hbounds;apply read_mem
    simpa only[length_snoc] using (show 0 ≤ k ∧ k < Zlength products_before_append+1 from by omega)
  rw[length_snoc] at hlen
  have hsp :
    (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) ((products_before_append++[(Znth j products_before_append 0*v)])))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((replace_Znth (Znth j products_before_append 0*v) 1 bitmap))) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) (((products_before_append++[(Znth j products_before_append 0*v)]))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= (count + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : ((count + 1) <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : ((count + 1) = ((@Zlength Int) (((products_before_append++[(Znth j products_before_append 0*v)]))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (1 = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) (((replace_Znth (Znth j products_before_append 0*v) 1 bitmap)))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k ((products_before_append++[(Znth j products_before_append 0*v)])) (0 : Int))) ∧ ((Znth k ((products_before_append++[(Znth j products_before_append 0*v)])) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) ((products_before_append++[(Znth j products_before_append 0*v)])) 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x ((products_before_append++[(Znth j products_before_append 0*v)])) ((replace_Znth (Znth j products_before_append 0*v) 1 bitmap))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,(products_before_append++[(Znth j products_before_append 0*v)]),(replace_Znth (Znth j products_before_append 0*v) 1 bitmap),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= (count + 1)) ” &&
  “ ((count + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ ((count + 1) = ((@Zlength Int) (products))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products 1) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))))) ” &&
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) <= (((@Zlength Int) (products_before_append)) + 1)) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) = ((@Zlength Int) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap)))) = (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (products_before_append)) + 1))) -> ((1 <= (Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int)) <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))))) ” &&
  “ (ValuableOuterState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableForcedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableAlignedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableClosureState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))))) (j + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) 1) ” &&
  “ (ValuableBitmap ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_2 := by
  change canonical_solver_entail_wit_6_2
  unfold canonical_solver_entail_wit_6_2
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  have hbr:=base_read base_products products_before_append old j H40 (by omega)
  have hp:1 ≤ (Znth j products_before_append 0*v) ∧ (Znth j products_before_append 0*v) ≤ x:=by constructor <;> assumption
  have hd:∃z,x=(Znth j products_before_append 0*v)*z:=by
    exact ⟨1,by omega⟩
  have hn:=bitmap_zero x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) H2
  have hcl:=closure_append x segment v base_products j products_before_append reaches (Znth j products_before_append 0*v) (by omega) (by rw[hbr]) hp hd hn H53
  have hbm:=bitmap_append x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) (by assumption)
  have hbase:=base_append base_products products_before_append old (Znth j products_before_append 0*v) H40 (by omega)
  rw[if_pos H1] at hcl
  have hbounds:=closure_products_bounds x segment v base_products (j+1) (products_before_append++[(Znth j products_before_append 0*v)]) 1 hcl
  have hlen:=nodup_bounded_length x (products_before_append++[(Znth j products_before_append 0*v)]) (by omega) hcl.2.1 hbounds
  have hpb:∀k,0 ≤ k ∧ k < count+1 → 1 ≤ Znth k ((products_before_append++[(Znth j products_before_append 0*v)]):List Int) 0 ∧ Znth k ((products_before_append++[(Znth j products_before_append 0*v)]):List Int) 0 ≤ x:=by
    intro k hk;apply hbounds;apply read_mem
    simpa only[length_snoc] using (show 0 ≤ k ∧ k < Zlength products_before_append+1 from by omega)
  rw[length_snoc] at hlen
  have hsp :
    (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) ((products_before_append++[(Znth j products_before_append 0*v)])))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((replace_Znth (Znth j products_before_append 0*v) 1 bitmap))) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) (((products_before_append++[(Znth j products_before_append 0*v)]))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= (count + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : ((count + 1) <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : ((count + 1) = ((@Zlength Int) (((products_before_append++[(Znth j products_before_append 0*v)]))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (1 = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) (((replace_Znth (Znth j products_before_append 0*v) 1 bitmap)))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k ((products_before_append++[(Znth j products_before_append 0*v)])) (0 : Int))) ∧ ((Znth k ((products_before_append++[(Znth j products_before_append 0*v)])) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) ((products_before_append++[(Znth j products_before_append 0*v)])) 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x ((products_before_append++[(Znth j products_before_append 0*v)])) ((replace_Znth (Znth j products_before_append 0*v) 1 bitmap))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,(products_before_append++[(Znth j products_before_append 0*v)]),(replace_Znth (Znth j products_before_append 0*v) 1 bitmap),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products 1) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append 1) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_3 := by
  change canonical_solver_entail_wit_6_3
  unfold canonical_solver_entail_wit_6_3
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  have hbr:=base_read base_products products_before_append old j H40 (by omega)
  have hp:1 ≤ (Znth j products_before_append 0*v) ∧ (Znth j products_before_append 0*v) ≤ x:=by constructor <;> assumption
  have hd:∃z,x=(Znth j products_before_append 0*v)*z:=by
    exact ⟨1,by omega⟩
  have hin:=bitmap_nonzero x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) H2
  have hcl:=closure_duplicate x segment v base_products j products_before_append reaches (Znth j products_before_append 0*v) (by omega) (by rw[hbr]) hin H53
  rw[if_pos H1] at hcl
  have hbounds:=closure_products_bounds x segment v base_products (j+1) products_before_append 1 hcl
  have hlen:=nodup_bounded_length x products_before_append (by omega) hcl.2.1 hbounds
  have hpb:∀k,0 ≤ k ∧ k < count → 1 ≤ Znth k (products_before_append:List Int) 0 ∧ Znth k (products_before_append:List Int) 0 ≤ x:=by
    intro k hk;apply hbounds;apply read_mem
    simpa only[length_snoc] using (show 0 ≤ k ∧ k < Zlength products_before_append from by omega)
  have hsp :
    (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products_before_append))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (count = ((@Zlength Int) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (1 = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products_before_append) (0 : Int))) ∧ ((Znth k (products_before_append) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) (products_before_append) 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x (products_before_append) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products_before_append,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products 1) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) = x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append 1) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_4 := by
  change canonical_solver_entail_wit_6_4
  unfold canonical_solver_entail_wit_6_4
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  have hbr:=base_read base_products products_before_append old j H40 (by omega)
  have hp:1 ≤ (Znth j products_before_append 0*v) ∧ (Znth j products_before_append 0*v) ≤ x:=by constructor <;> assumption
  have hd:∃z,x=(Znth j products_before_append 0*v)*z:=by
    exact ⟨1,by omega⟩
  have hin:=bitmap_nonzero x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) H2
  have hcl:=closure_duplicate x segment v base_products j products_before_append reaches (Znth j products_before_append 0*v) (by omega) (by rw[hbr]) hin H53
  rw[if_pos H1] at hcl
  have hbounds:=closure_products_bounds x segment v base_products (j+1) products_before_append 1 hcl
  have hlen:=nodup_bounded_length x products_before_append (by omega) hcl.2.1 hbounds
  have hpb:∀k,0 ≤ k ∧ k < count → 1 ≤ Znth k (products_before_append:List Int) 0 ∧ Znth k (products_before_append:List Int) 0 ≤ x:=by
    intro k hk;apply hbounds;apply read_mem
    simpa only[length_snoc] using (show 0 ≤ k ∧ k < Zlength products_before_append from by omega)
  have hsp :
    (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products_before_append))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (count = ((@Zlength Int) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (1 = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products_before_append) (0 : Int))) ∧ ((Znth k (products_before_append) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) (products_before_append) 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x (products_before_append) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products_before_append,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= (count + 1)) ” &&
  “ ((count + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ ((count + 1) = ((@Zlength Int) (products))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))))) ” &&
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) <= (((@Zlength Int) (products_before_append)) + 1)) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) = ((@Zlength Int) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap)))) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (products_before_append)) + 1))) -> ((1 <= (Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))))) (j + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) 1) ” &&
  “ (ValuableBitmap x (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_5 := by
  change canonical_solver_entail_wit_6_5
  unfold canonical_solver_entail_wit_6_5
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  have hbr:=base_read base_products products_before_append old j H40 (by omega)
  have hp:1 ≤ (Znth j products_before_append 0*v) ∧ (Znth j products_before_append 0*v) ≤ x:=by constructor <;> assumption
  have hd:∃z,x=(Znth j products_before_append 0*v)*z:=by
    exact rem_zero_divides x (Znth j products_before_append 0*v) (by assumption)
  have hn:=bitmap_zero x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) H2
  have hcl:=closure_append x segment v base_products j products_before_append reaches (Znth j products_before_append 0*v) (by omega) (by rw[hbr]) hp hd hn H53
  have hbm:=bitmap_append x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) (by assumption)
  have hbase:=base_append base_products products_before_append old (Znth j products_before_append 0*v) H40 (by omega)
  rw[if_neg H1] at hcl
  have hbounds:=closure_products_bounds x segment v base_products (j+1) (products_before_append++[(Znth j products_before_append 0*v)]) reaches hcl
  have hlen:=nodup_bounded_length x (products_before_append++[(Znth j products_before_append 0*v)]) (by omega) hcl.2.1 hbounds
  have hpb:∀k,0 ≤ k ∧ k < count+1 → 1 ≤ Znth k ((products_before_append++[(Znth j products_before_append 0*v)]):List Int) 0 ∧ Znth k ((products_before_append++[(Znth j products_before_append 0*v)]):List Int) 0 ≤ x:=by
    intro k hk;apply hbounds;apply read_mem
    simpa only[length_snoc] using (show 0 ≤ k ∧ k < Zlength products_before_append+1 from by omega)
  rw[length_snoc] at hlen
  have hsp :
    (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) ((products_before_append++[(Znth j products_before_append 0*v)])))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((replace_Znth (Znth j products_before_append 0*v) 1 bitmap))) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) (((products_before_append++[(Znth j products_before_append 0*v)]))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= (count + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : ((count + 1) <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : ((count + 1) = ((@Zlength Int) (((products_before_append++[(Znth j products_before_append 0*v)]))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (reaches = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) (((replace_Znth (Znth j products_before_append 0*v) 1 bitmap)))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k ((products_before_append++[(Znth j products_before_append 0*v)])) (0 : Int))) ∧ ((Znth k ((products_before_append++[(Znth j products_before_append 0*v)])) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) ((products_before_append++[(Znth j products_before_append 0*v)])) reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x ((products_before_append++[(Znth j products_before_append 0*v)])) ((replace_Znth (Znth j products_before_append 0*v) 1 bitmap))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,(products_before_append++[(Znth j products_before_append 0*v)]),(replace_Znth (Znth j products_before_append 0*v) 1 bitmap),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= (count + 1)) ” &&
  “ ((count + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ ((count + 1) = ((@Zlength Int) (products))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) = (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))))) ” &&
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) <= (((@Zlength Int) (products_before_append)) + 1)) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ ((((@Zlength Int) (products_before_append)) + 1) = ((@Zlength Int) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap)))) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (((@Zlength Int) (products_before_append)) + 1))) -> ((1 <= (Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int)))))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ((products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))))) (j + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) (0 : Int)) ” &&
  “ (ValuableBitmap x (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int))) :: (@List.nil Int))) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * (Znth i values (0 : Int)))) (1) (bitmap))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_6 := by
  change canonical_solver_entail_wit_6_6
  unfold canonical_solver_entail_wit_6_6
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  have hbr:=base_read base_products products_before_append old j H40 (by omega)
  have hp:1 ≤ (Znth j products_before_append 0*v) ∧ (Znth j products_before_append 0*v) ≤ x:=by constructor <;> assumption
  have hd:∃z,x=(Znth j products_before_append 0*v)*z:=by
    exact rem_zero_divides x (Znth j products_before_append 0*v) (by assumption)
  have hn:=bitmap_zero x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) H2
  have hcl:=closure_append x segment v base_products j products_before_append reaches (Znth j products_before_append 0*v) (by omega) (by rw[hbr]) hp hd hn H53
  have hbm:=bitmap_append x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) (by assumption)
  have hbase:=base_append base_products products_before_append old (Znth j products_before_append 0*v) H40 (by omega)
  rw[if_neg H1] at hcl
  have hbounds:=closure_products_bounds x segment v base_products (j+1) (products_before_append++[(Znth j products_before_append 0*v)]) reaches hcl
  have hlen:=nodup_bounded_length x (products_before_append++[(Znth j products_before_append 0*v)]) (by omega) hcl.2.1 hbounds
  have hpb:∀k,0 ≤ k ∧ k < count+1 → 1 ≤ Znth k ((products_before_append++[(Znth j products_before_append 0*v)]):List Int) 0 ∧ Znth k ((products_before_append++[(Znth j products_before_append 0*v)]):List Int) 0 ≤ x:=by
    intro k hk;apply hbounds;apply read_mem
    simpa only[length_snoc] using (show 0 ≤ k ∧ k < Zlength products_before_append+1 from by omega)
  rw[length_snoc] at hlen
  have hsp :
    (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (products_before_append ++ (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) ((products_before_append++[(Znth j products_before_append 0*v)])))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((replace_Znth (Znth j products_before_append 0*v) 1 bitmap))) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) (((products_before_append++[(Znth j products_before_append 0*v)]))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= (count + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : ((count + 1) <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : ((count + 1) = ((@Zlength Int) (((products_before_append++[(Znth j products_before_append 0*v)]))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (reaches = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) (((replace_Znth (Znth j products_before_append 0*v) 1 bitmap)))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k ((products_before_append++[(Znth j products_before_append 0*v)])) (0 : Int))) ∧ ((Znth k ((products_before_append++[(Znth j products_before_append 0*v)])) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) ((products_before_append++[(Znth j products_before_append 0*v)])) reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x ((products_before_append++[(Znth j products_before_append 0*v)])) ((replace_Znth (Znth j products_before_append 0*v) 1 bitmap))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,(products_before_append++[(Znth j products_before_append 0*v)]),(replace_Znth (Znth j products_before_append 0*v) 1 bitmap),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = 1)) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append 1) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_7 := by
  change canonical_solver_entail_wit_6_7
  unfold canonical_solver_entail_wit_6_7
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  have hbr:=base_read base_products products_before_append old j H40 (by omega)
  have hp:1 ≤ (Znth j products_before_append 0*v) ∧ (Znth j products_before_append 0*v) ≤ x:=by constructor <;> assumption
  have hd:∃z,x=(Znth j products_before_append 0*v)*z:=by
    exact rem_zero_divides x (Znth j products_before_append 0*v) (by assumption)
  have hin:=bitmap_nonzero x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) H2
  have hcl:=closure_duplicate x segment v base_products j products_before_append reaches (Znth j products_before_append 0*v) (by omega) (by rw[hbr]) hin H53
  rw[if_neg H1] at hcl
  have hbounds:=closure_products_bounds x segment v base_products (j+1) products_before_append reaches hcl
  have hlen:=nodup_bounded_length x products_before_append (by omega) hcl.2.1 hbounds
  have hpb:∀k,0 ≤ k ∧ k < count → 1 ≤ Znth k (products_before_append:List Int) 0 ∧ Znth k (products_before_append:List Int) 0 ≤ x:=by
    intro k hk;apply hbounds;apply read_mem
    simpa only[length_snoc] using (show 0 ≤ k ∧ k < Zlength products_before_append from by omega)
  have hsp :
    (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products_before_append))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (count = ((@Zlength Int) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (reaches = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products_before_append) (0 : Int))) ∧ ((Znth k (products_before_append) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) (products_before_append) reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x (products_before_append) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products_before_append,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) ≠ x)) (PreH2 : ((Znth ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) bitmap (0 : Int)) ≠ (0 : Int))) (PreH3 : (1 <= ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v))) (PreH4 : (((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v) <= x)) (PreH5 : (reaches <= INT_MAX)) (PreH6 : (j <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (old <= INT_MAX)) (PreH9 : (segments <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (reaches >= INT_MIN)) (PreH14 : (j >= INT_MIN)) (PreH15 : (count >= INT_MIN)) (PreH16 : (old >= INT_MIN)) (PreH17 : (segments >= INT_MIN)) (PreH18 : (v >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) = (0 : Int))) (PreH22 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH23 : (j < old)) (PreH24 : (n = ((@Zlength Int) (values)))) (PreH25 : (2 <= x)) (PreH26 : (x <= 100000)) (PreH27 : (1 <= ((@Zlength Int) (values)))) (PreH28 : (((@Zlength Int) (values)) <= 100000)) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH30 : (Pre x values)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : (v = (Znth i values (0 : Int)))) (PreH34 : (1 <= v)) (PreH35 : (v <= x)) (PreH36 : ((Z.rem x v) = (0 : Int))) (PreH37 : (1 <= segments)) (PreH38 : (segments <= (i + 1))) (PreH39 : (old = ((@Zlength Int) (base_products)))) (PreH40 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH41 : (1 <= old)) (PreH42 : (old <= count)) (PreH43 : (count <= x)) (PreH44 : ((0 : Int) <= j)) (PreH45 : (j <= old)) (PreH46 : (count = ((@Zlength Int) (products_before_append)))) (PreH47 : (reaches = (0 : Int))) (PreH48 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH49 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH50 : (ValuableOuterState x values i segments base_products)) (PreH51 : (ValuableForcedHistory x values i segments base_products)) (PreH52 : (ValuableAlignedHistory x values i segments base_products)) (PreH53 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH54 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_8 := by
  change canonical_solver_entail_wit_6_8
  unfold canonical_solver_entail_wit_6_8
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54
  have hbr:=base_read base_products products_before_append old j H40 (by omega)
  have hp:1 ≤ (Znth j products_before_append 0*v) ∧ (Znth j products_before_append 0*v) ≤ x:=by constructor <;> assumption
  have hd:∃z,x=(Znth j products_before_append 0*v)*z:=by
    exact rem_zero_divides x (Znth j products_before_append 0*v) (by assumption)
  have hin:=bitmap_nonzero x products_before_append bitmap (Znth j products_before_append 0*v) H54 (by omega) H2
  have hcl:=closure_duplicate x segment v base_products j products_before_append reaches (Znth j products_before_append 0*v) (by omega) (by rw[hbr]) hin H53
  rw[if_neg H1] at hcl
  have hbounds:=closure_products_bounds x segment v base_products (j+1) products_before_append reaches hcl
  have hlen:=nodup_bounded_length x products_before_append (by omega) hcl.2.1 hbounds
  have hpb:∀k,0 ≤ k ∧ k < count → 1 ≤ Znth k (products_before_append:List Int) 0 ∧ Znth k (products_before_append:List Int) 0 ≤ x:=by
    intro k hk;apply hbounds;apply read_mem
    simpa only[length_snoc] using (show 0 ≤ k ∧ k < Zlength products_before_append from by omega)
  have hsp :
    (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products_before_append))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (count = ((@Zlength Int) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (reaches = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products_before_append) (0 : Int))) ∧ ((Znth k (products_before_append) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) (products_before_append) reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x (products_before_append) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products_before_append,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = (0 : Int))) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_9 := by
  change canonical_solver_entail_wit_6_9
  unfold canonical_solver_entail_wit_6_9
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  have hbr:=base_read base_products products_before_append old j H19 (by omega)
  have hinvalid:x < Znth j base_products 0*v ∨ Z.rem x (Znth j base_products 0*v)≠0:=by
    rw[hbr]
    left;exact quot_product_strict x v _ (by omega) (by omega) H1
  have hcl:=closure_skip x segment v base_products j products_before_append reaches (by omega) H32 hinvalid
  have hsp :
    (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products_before_append))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (count = ((@Zlength Int) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (reaches = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products_before_append) (0 : Int))) ∧ ((Znth k (products_before_append) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) (products_before_append) reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x (products_before_append) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products_before_append,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) > (Z.quot x v))) (PreH2 : (j < old)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= x)) (PreH5 : (x <= 100000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH9 : (Pre x values)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (v = (Znth i values (0 : Int)))) (PreH13 : (1 <= v)) (PreH14 : (v <= x)) (PreH15 : ((Z.rem x v) = (0 : Int))) (PreH16 : (1 <= segments)) (PreH17 : (segments <= (i + 1))) (PreH18 : (old = ((@Zlength Int) (base_products)))) (PreH19 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH20 : (1 <= old)) (PreH21 : (old <= count)) (PreH22 : (count <= x)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= old)) (PreH25 : (count = ((@Zlength Int) (products_before_append)))) (PreH26 : (reaches = 1)) (PreH27 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH29 : (ValuableOuterState x values i segments base_products)) (PreH30 : (ValuableForcedHistory x values i segments base_products)) (PreH31 : (ValuableAlignedHistory x values i segments base_products)) (PreH32 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH33 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append 1) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_10 := by
  change canonical_solver_entail_wit_6_10
  unfold canonical_solver_entail_wit_6_10
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  have hbr:=base_read base_products products_before_append old j H19 (by omega)
  have hinvalid:x < Znth j base_products 0*v ∨ Z.rem x (Znth j base_products 0*v)≠0:=by
    rw[hbr]
    left;exact quot_product_strict x v _ (by omega) (by omega) H1
  have hcl:=closure_skip x segment v base_products j products_before_append reaches (by omega) H32 hinvalid
  have hsp :
    (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products_before_append))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (count = ((@Zlength Int) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (reaches = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products_before_append) (0 : Int))) ∧ ((Znth k (products_before_append) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) (products_before_append) reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x (products_before_append) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products_before_append,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = 1)) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append 1) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_11 := by
  change canonical_solver_entail_wit_6_11
  unfold canonical_solver_entail_wit_6_11
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hbr:=base_read base_products products_before_append old j H20 (by omega)
  have hinvalid:x < Znth j base_products 0*v ∨ Z.rem x (Znth j base_products 0*v)≠0:=by
    rw[hbr]
    right;exact H1
  have hcl:=closure_skip x segment v base_products j products_before_append reaches (by omega) H33 hinvalid
  have hsp :
    (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products_before_append))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (count = ((@Zlength Int) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (reaches = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products_before_append) (0 : Int))) ∧ ((Znth k (products_before_append) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) (products_before_append) reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x (products_before_append) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products_before_append,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= (i + 1)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products))) ” &&
  “ (1 <= old) ” &&
  “ (old <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= old) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (reaches = (0 : Int)) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i segments base_products_2) ” &&
  “ (ValuableForcedHistory x values i segments base_products_2) ” &&
  “ (ValuableAlignedHistory x values i segments base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 (j + 1) products reaches) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products_before_append : (List Int)) (segment : (List Int)) (base_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : ((Z.rem x ((Znth (j - (0 : Int)) products_before_append (0 : Int)) * v)) ≠ (0 : Int))) (PreH2 : ((Znth (j - (0 : Int)) products_before_append (0 : Int)) <= (Z.quot x v))) (PreH3 : (j < old)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= x)) (PreH6 : (x <= 100000)) (PreH7 : (1 <= ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (values)) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH10 : (Pre x values)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (v = (Znth i values (0 : Int)))) (PreH14 : (1 <= v)) (PreH15 : (v <= x)) (PreH16 : ((Z.rem x v) = (0 : Int))) (PreH17 : (1 <= segments)) (PreH18 : (segments <= (i + 1))) (PreH19 : (old = ((@Zlength Int) (base_products)))) (PreH20 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products_before_append)))) (PreH21 : (1 <= old)) (PreH22 : (old <= count)) (PreH23 : (count <= x)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= old)) (PreH26 : (count = ((@Zlength Int) (products_before_append)))) (PreH27 : (reaches = (0 : Int))) (PreH28 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_before_append (0 : Int))) ∧ ((Znth k products_before_append (0 : Int)) <= x)))) (PreH30 : (ValuableOuterState x values i segments base_products)) (PreH31 : (ValuableForcedHistory x values i segments base_products)) (PreH32 : (ValuableAlignedHistory x values i segments base_products)) (PreH33 : (ValuableClosureState x segment v base_products j products_before_append reaches)) (PreH34 : (ValuableBitmap x products_before_append bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) ” &&
  “ (ValuableOuterState x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableForcedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableAlignedHistory x values i segments ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products_before_append))))) (products_before_append)) (j + 1) products_before_append (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_6_12 := by
  change canonical_solver_entail_wit_6_12
  unfold canonical_solver_entail_wit_6_12
  left
  intro values a n x products_before_append segment base_products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34
  have hbr:=base_read base_products products_before_append old j H20 (by omega)
  have hinvalid:x < Znth j base_products 0*v ∨ Z.rem x (Znth j base_products 0*v)≠0:=by
    rw[hbr]
    right;exact H1
  have hcl:=closure_skip x segment v base_products j products_before_append reaches (by omega) H33 hinvalid
  have hsp :
    (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_before_append)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products_before_append))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (old <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= old) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (count = ((@Zlength Int) ((products_before_append)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (reaches = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products_before_append) (0 : Int))) ∧ ((Znth k (products_before_append) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableOuterState x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableForcedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableAlignedHistory x values i segments (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClosureState x (segment) v (base_products) (j + 1) (products_before_append) reaches) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp30 : (ValuableBitmap x (products_before_append) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products_before_append,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = 1)) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= (segments + 1)) ” &&
  “ ((segments + 1) <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products_2))) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i ((segments + 1) - 1) base_products_2) ” &&
  “ (ValuableForcedHistory x values i ((segments + 1) - 1) base_products_2) ” &&
  “ (ValuableAlignedHistory x values i ((segments + 1) - 1) base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 old products_2 1) ” &&
  “ (ValuableClearingState x products_2 (0 : Int) bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_2)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = 1)) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches ≠ (0 : Int))) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (2 <= (segments + 1)) ” &&
  “ ((segments + 1) <= (i + 2)) ” &&
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))))) ” &&
  “ (1 <= ((@Zlength Int) (products))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (products))) ” &&
  “ (ValuableOuterState x values i ((segments + 1) - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableForcedHistory x values i ((segments + 1) - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableAlignedHistory x values i ((segments + 1) - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products)) ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) products 1) ” &&
  “ (ValuableClearingState x products (0 : Int) bitmap) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  left
  intro values a n x segment base_products products bitmap i v segments old count reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  have hcl:ValuableClosureState x segment v base_products old products 1:=by simpa only[H22] using H28
  have hclear:ValuableClearingState x products 0 bitmap:=by
    unfold ValuableClearingState;rw[sublist_self products (Zlength products) rfl];exact H29
  have hsp :
    (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (2 <= (segments + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : ((segments + 1) <= (i + 2)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (count = ((@Zlength Int) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (1 <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((0 : Int) <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (reaches = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products) (0 : Int))) ∧ ((Znth k (products) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : (ValuableOuterState x values i ((segments + 1) - 1) (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableForcedHistory x values i ((segments + 1) - 1) (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableAlignedHistory x values i ((segments + 1) - 1) (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableClosureState x (segment) v (base_products) old (products) 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClearingState x (products) (0 : Int) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j < count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) ((Znth (j - (0 : Int)) products (0 : Int))) ((0 : Int)) (bitmap)))
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (products_2))) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= count) ” &&
  “ (reaches = 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products_2) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products_2) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 old products_2 1) ” &&
  “ (ValuableClearingState x products_2 (j + 1) bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_2)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) ,
forall (PreH1 : (j < count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  TT && emp 
|--
  EX segment_2 : (List Int),
  “ (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (products))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth (j - (0 : Int)) products (0 : Int))) ((0 : Int)) (bitmap)))) = (x + 1)) ” &&
  “ (ValuableOuterState x values i (segments - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products))) ” &&
  “ (ValuableClosureState x segment_2 (Znth i values (0 : Int)) ((@sublist Int) ((0 : Int)) (((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products))))) (products)) ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (products)))) products 1) ” &&
  “ (ValuableClearingState x products (j + 1) ((@replace_Znth Int) ((Znth (j - (0 : Int)) products (0 : Int))) ((0 : Int)) (bitmap))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  left
  intro values a n x segment base_products products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  have hcl:=bitmap_clear_step x products bitmap j (by omega) H25 H30.2.1 (by intro k hk;apply H26;omega) H31
  have hsp :
    (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) ((Znth (j - (0 : Int)) products (0 : Int))) ((0 : Int)) (bitmap)))
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((replace_Znth (Znth j products 0) 0 bitmap))) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (2 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 2)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (count = ((@Zlength Int) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (1 <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : ((0 : Int) <= (j + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : ((j + 1) <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (reaches = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (((@Zlength Int) (((replace_Znth (Znth j products 0) 0 bitmap)))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products) (0 : Int))) ∧ ((Znth k (products) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : (ValuableOuterState x values i (segments - 1) (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableForcedHistory x values i (segments - 1) (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp27 : (ValuableAlignedHistory x values i (segments - 1) (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp28 : (ValuableClosureState x (segment) v (base_products) old (products) 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp29 : (ValuableClearingState x (products) (j + 1) ((replace_Znth (Znth j products 0) 0 bitmap))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products,(replace_Znth (Znth j products 0) 0 bitmap),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (j >= count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (1) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full products_buf count ((@replace_Znth Int) ((0 : Int)) (1) (products)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX base_products_2 : (List Int), EX old_products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products_2))) ” &&
  “ (base_products_2 = ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (1 = 1) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= x) ” &&
  “ (reaches = 1) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products_2) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products_2) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products_2) ” &&
  “ (ValuableClosureState x segment_2 v base_products_2 old old_products 1) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ (ValuableBitmap x (1 :: (@List.nil Int)) bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) 1 (1 :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.undef_seg products_buf 1 (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (j : Int) (reaches : Int) (products_buf : Int) ,
forall (PreH1 : (j >= count)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (v = (Znth i values (0 : Int)))) (PreH12 : (1 <= v)) (PreH13 : (v <= x)) (PreH14 : ((Z.rem x v) = (0 : Int))) (PreH15 : (2 <= segments)) (PreH16 : (segments <= (i + 2))) (PreH17 : (old = ((@Zlength Int) (base_products)))) (PreH18 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH19 : (count = ((@Zlength Int) (products)))) (PreH20 : (1 <= count)) (PreH21 : (count <= x)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= count)) (PreH24 : (reaches = 1)) (PreH25 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH27 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH28 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH29 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH30 : (ValuableClosureState x segment v base_products old products 1)) (PreH31 : (ValuableClearingState x products j bitmap)) ,
  (naive_C_Rules.IntArray.full products_buf count ((@replace_Znth Int) ((0 : Int)) (1) (products)))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
|--
  EX segment_2 : (List Int), EX old_products : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (((@sublist Int) ((0 : Int)) (old) (old_products))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= x) ” &&
  “ (reaches = 1) ” &&
  “ (ValuableOuterState x values i (segments - 1) ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (ValuableClosureState x segment_2 v ((@sublist Int) ((0 : Int)) (old) (old_products)) old old_products 1) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (1) (1) (bitmap)))) = (x + 1)) ” &&
  “ (ValuableBitmap x (1 :: (@List.nil Int)) ((@replace_Znth Int) (1) (1) (bitmap))) ”
  &&  (naive_C_Rules.IntArray.seg products_buf (0 : Int) 1 (1 :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.undef_seg products_buf 1 (x + 1))
)

theorem proof_of_solver_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_11 := by
  change canonical_solver_entail_wit_11
  unfold canonical_solver_entail_wit_11
  left
  intro values a n x segment base_products products bitmap i v segments old count j reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  have hje:j=Zlength products:=by omega
  have hbm:=bitmap_reset x products bitmap (by omega) (by assumption) (by simpa only[hje] using H31)
  have hprefix:sublist 0 1 (replace_Znth 0 1 products)=[1]:=by
    have hh:=sublist_single 0 0 (replace_Znth 0 1 products) (by rw[replace_length];omega)
    rw[Znth_replace_Znth_Same 0 products 0 1 (by omega)] at hh
    exact hh
  have hsp :
    (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (1) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full products_buf count ((@replace_Znth Int) ((0 : Int)) (1) (products)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) 1 (1 :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.undef_seg products_buf 1 (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((replace_Znth 1 1 bitmap))) := by
    try simp only[Int.sub_zero]
    sep_apply (naive_C_Rules.IntArray.full_split_to_seg products_buf 1 count (replace_Znth 0 1 products) (by omega))
    rw[hprefix]
    sep_apply (naive_C_Rules.IntArray.seg_to_undef_seg products_buf 1 count (sublist 1 count (replace_Znth 0 1 products)))
    sep_apply (naive_C_Rules.IntArray.undef_seg_merge_to_undef_seg products_buf 1 count (x+1) (by omega))
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (v = (Znth i values (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (v <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : ((Z.rem x v) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (2 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (segments <= (i + 2)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : (old = ((@Zlength Int) ((base_products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : ((base_products) = ((@sublist Int) ((0 : Int)) (old) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (1 = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (1 <= 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (1 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp20 : (reaches = 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp21 : (ValuableOuterState x values i (segments - 1) (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp22 : (ValuableForcedHistory x values i (segments - 1) (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp23 : (ValuableAlignedHistory x values i (segments - 1) (base_products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp24 : (ValuableClosureState x (segment) v (base_products) old (products) 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp25 : (((@Zlength Int) (((replace_Znth 1 1 bitmap)))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp26 : (ValuableBitmap x (1 :: (@List.nil Int)) ((replace_Znth 1 1 bitmap))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨segment,base_products,products,(replace_Znth 1 1 bitmap),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) ((1 :: (@List.nil Int)) ++ (v :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
|--
  “ ((Znth v bitmap (0 : Int)) = (0 : Int)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < (x + 1)) ” &&
  “ (reaches <= INT_MAX) ” &&
  “ (count <= INT_MAX) ” &&
  “ (old <= INT_MAX) ” &&
  “ (segments <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (reaches >= INT_MIN) ” &&
  “ (count >= INT_MIN) ” &&
  “ (old >= INT_MIN) ” &&
  “ (segments >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (v = (Znth i values (0 : Int))) ” &&
  “ (1 <= v) ” &&
  “ (v <= x) ” &&
  “ ((Z.rem x v) = (0 : Int)) ” &&
  “ (2 <= segments) ” &&
  “ (segments <= (i + 2)) ” &&
  “ (old = ((@Zlength Int) (base_products))) ” &&
  “ (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products))) ” &&
  “ (count = 1) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (reaches = 1) ” &&
  “ (ValuableOuterState x values i (segments - 1) base_products) ” &&
  “ (ValuableForcedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableAlignedHistory x values i (segments - 1) base_products) ” &&
  “ (ValuableClosureState x segment v base_products old old_products 1) ” &&
  “ (((@Zlength Int) (bitmap)) = (x + 1)) ” &&
  “ (ValuableBitmap x (1 :: (@List.nil Int)) bitmap) ”
  &&  (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (1 :: (v :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  TT && emp 
|--
  “ (((1 :: (@List.nil Int)) ++ (v :: (@List.nil Int))) = (1 :: (v :: (@List.nil Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_13 := by
  change canonical_solver_entail_wit_13
  unfold canonical_solver_entail_wit_13
  right
  intro values n x segment base_products old_products bitmap i v segments old count reaches H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (((1 :: (@List.nil Int)) ++ (v :: (@List.nil Int))) = (1 :: (v :: (@List.nil Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_14_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (1 :: (v :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
|--
  EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= ((i + 1) + 1)) ” &&
  “ ((count + 1) = ((@Zlength Int) (products))) ” &&
  “ (1 <= (count + 1)) ” &&
  “ ((count + 1) <= x) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (i + 1) segments products) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products) ” &&
  “ (ValuableAlignedHistory x values (i + 1) segments products) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) = (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  TT && emp 
|--
  “ (ValuableBitmap x (1 :: (v :: (@List.nil Int))) ((@replace_Znth Int) (v) (1) (bitmap))) ” &&
  “ (ValuableAlignedHistory x values (i + 1) segments (1 :: (v :: (@List.nil Int)))) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments (1 :: (v :: (@List.nil Int)))) ” &&
  “ (ValuableOuterState x values (i + 1) segments (1 :: (v :: (@List.nil Int)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k (1 :: (v :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (1 :: (v :: (@List.nil Int))) (0 : Int)) <= x))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (v) (1) (bitmap)))) = (x + 1)) ” &&
  “ ((1 + 1) = ((@Zlength Int) ((1 :: (v :: (@List.nil Int)))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_14_1 := by
  change canonical_solver_entail_wit_14_1
  unfold canonical_solver_entail_wit_14_1
  left
  intro values a n x segment base_products old_products bitmap i v segments old count reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42
  have hd:=rem_zero_divides x v (by assumption)
  have hbnd:1 ≤ v ∧ v ≤ x:=by omega
  have hnot:=bitmap_zero x [1] bitmap v H42 (by omega) H1
  have hv1:v≠1:=by simpa only[List.mem_singleton] using hnot
  have hr:=(table_singleton x v (by omega) hbnd hd).1 hv1
  have hbm:=bitmap_append x [1] bitmap v H42 (by omega) (by assumption)
  have hac:=closure_to_cut x values i (segments-1) base_products old_products [1,v] segment v H22 (by omega) (by omega) (by assumption) H39 (by simpa only[←H31] using H40) hr
  have ha:ValuableAlignedHistory x values (i+1) segments [1,v]:=by simpa only[Int.sub_add_cancel] using hac
  have ho:=aligned_to_outer x values (i+1) segments [1,v] ha
  have hf:=aligned_to_forced x values (i+1) segments [1,v] ha
  have hpb:∀k,0 ≤ k ∧ k < count+1 → 1 ≤ Znth k ([1,v]:List Int) 0 ∧ Znth k ([1,v]:List Int) 0 ≤ x:=by
    intro k hk
    have hkcases:k=0 ∨ k=1:=by omega
    rcases hkcases with rfl|rfl
    · change 1 ≤ (1:Int) ∧ 1 ≤ x;omega
    · change 1 ≤ v ∧ v ≤ x;omega
  have hsp :
    (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (1 :: (v :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((@replace_Znth Int) (v) (1) (bitmap)))
  ** (naive_C_Rules.IntArray.full a n values)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) (count + 1) (([1,v]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg products_buf (count + 1) (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) ((replace_Znth v 1 bitmap))) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (segments <= ((i + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : ((count + 1) = ((@Zlength Int) ((([1,v]:List Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : (1 <= (count + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : ((count + 1) <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (((@Zlength Int) (((replace_Znth v 1 bitmap)))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> ((1 <= (Znth k (([1,v]:List Int)) (0 : Int))) ∧ ((Znth k (([1,v]:List Int)) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (ValuableOuterState x values (i + 1) segments (([1,v]:List Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (ValuableForcedHistory x values (i + 1) segments (([1,v]:List Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (ValuableAlignedHistory x values (i + 1) segments (([1,v]:List Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (ValuableBitmap x (([1,v]:List Int)) ((replace_Znth v 1 bitmap))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨([1,v]:List Int),(replace_Znth v 1 bitmap),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_14_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
|--
  EX products : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= ((i + 1) + 1)) ” &&
  “ (count = ((@Zlength Int) (products))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (i + 1) segments products) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products) ” &&
  “ (ValuableAlignedHistory x values (i + 1) segments products) ” &&
  “ (ValuableBitmap x products bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (old_products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : ((Znth v bitmap (0 : Int)) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v < (x + 1))) (PreH4 : (reaches <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (old <= INT_MAX)) (PreH7 : (segments <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (reaches >= INT_MIN)) (PreH11 : (count >= INT_MIN)) (PreH12 : (old >= INT_MIN)) (PreH13 : (segments >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength Int) (values)))) (PreH17 : (2 <= x)) (PreH18 : (x <= 100000)) (PreH19 : (1 <= ((@Zlength Int) (values)))) (PreH20 : (((@Zlength Int) (values)) <= 100000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH22 : (Pre x values)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i < n)) (PreH25 : (v = (Znth i values (0 : Int)))) (PreH26 : (1 <= v)) (PreH27 : (v <= x)) (PreH28 : ((Z.rem x v) = (0 : Int))) (PreH29 : (2 <= segments)) (PreH30 : (segments <= (i + 2))) (PreH31 : (old = ((@Zlength Int) (base_products)))) (PreH32 : (base_products = ((@sublist Int) ((0 : Int)) (old) (old_products)))) (PreH33 : (count = 1)) (PreH34 : (1 <= count)) (PreH35 : (count <= x)) (PreH36 : (reaches = 1)) (PreH37 : (ValuableOuterState x values i (segments - 1) base_products)) (PreH38 : (ValuableForcedHistory x values i (segments - 1) base_products)) (PreH39 : (ValuableAlignedHistory x values i (segments - 1) base_products)) (PreH40 : (ValuableClosureState x segment v base_products old old_products 1)) (PreH41 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH42 : (ValuableBitmap x (1 :: (@List.nil Int)) bitmap)) ,
  TT && emp 
|--
  “ (ValuableAlignedHistory x values (i + 1) segments (1 :: (@List.nil Int))) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments (1 :: (@List.nil Int))) ” &&
  “ (ValuableOuterState x values (i + 1) segments (1 :: (@List.nil Int))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (1 :: (@List.nil Int)) (0 : Int))) ∧ ((Znth k (1 :: (@List.nil Int)) (0 : Int)) <= x))) ” &&
  “ (1 = ((@Zlength Int) ((1 :: (@List.nil Int))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_14_2 := by
  change canonical_solver_entail_wit_14_2
  unfold canonical_solver_entail_wit_14_2
  left
  intro values a n x segment base_products old_products bitmap i v segments old count reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42
  have hd:=rem_zero_divides x v (by assumption)
  have hbnd:1 ≤ v ∧ v ≤ x:=by omega
  have hin:=bitmap_nonzero x [1] bitmap v H42 (by omega) H1
  have hv1:v=1:=List.mem_singleton.mp hin
  have hr:=(table_singleton x v (by omega) hbnd hd).2 hv1
  have hac:=closure_to_cut x values i (segments-1) base_products old_products [1] segment v H22 (by omega) (by omega) (by assumption) H39 (by simpa only[←H31] using H40) hr
  have ha:ValuableAlignedHistory x values (i+1) segments [1]:=by simpa only[Int.sub_add_cancel] using hac
  have ho:=aligned_to_outer x values (i+1) segments [1] ha
  have hf:=aligned_to_forced x values (i+1) segments [1] ha
  have hpb:∀k,0 ≤ k ∧ k < count → 1 ≤ Znth k ([1]:List Int) 0 ∧ Znth k ([1]:List Int) 0 ≤ x:=by
    intro k hk
    have he:k=0:=by omega
    subst k;change 1 ≤ (1:Int) ∧ 1 ≤ x;omega
  have hsp :
    (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (1 :: (@List.nil Int)))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (([1]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (segments <= ((i + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (count = ((@Zlength Int) ((([1]:List Int))))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : (1 <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (([1]:List Int)) (0 : Int))) ∧ ((Znth k (([1]:List Int)) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (ValuableOuterState x values (i + 1) segments (([1]:List Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (ValuableForcedHistory x values (i + 1) segments (([1]:List Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (ValuableAlignedHistory x values (i + 1) segments (([1]:List Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (ValuableBitmap x (([1]:List Int)) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨([1]:List Int),bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_14_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= ((i + 1) + 1)) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (i + 1) segments products_2) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products_2) ” &&
  “ (ValuableAlignedHistory x values (i + 1) segments products_2) ” &&
  “ (ValuableBitmap x products_2 bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_2)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (segment : (List Int)) (base_products : (List Int)) (products : (List Int)) (bitmap : (List Int)) (i : Int) (v : Int) (segments : Int) (old : Int) (count : Int) (reaches : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= ((@Zlength Int) (values)))) (PreH5 : (((@Zlength Int) (values)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH7 : (Pre x values)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (v = (Znth i values (0 : Int)))) (PreH11 : (1 <= v)) (PreH12 : (v <= x)) (PreH13 : ((Z.rem x v) = (0 : Int))) (PreH14 : (1 <= segments)) (PreH15 : (segments <= (i + 1))) (PreH16 : (old = ((@Zlength Int) (base_products)))) (PreH17 : (base_products = ((@sublist Int) ((0 : Int)) (old) (products)))) (PreH18 : (1 <= old)) (PreH19 : (old <= count)) (PreH20 : (count <= x)) (PreH21 : (count = ((@Zlength Int) (products)))) (PreH22 : (reaches = (0 : Int))) (PreH23 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH25 : (ValuableOuterState x values i segments base_products)) (PreH26 : (ValuableForcedHistory x values i segments base_products)) (PreH27 : (ValuableAlignedHistory x values i segments base_products)) (PreH28 : (ValuableClosureState x segment v base_products old products reaches)) (PreH29 : (ValuableBitmap x products bitmap)) (PreH30 : (reaches = (0 : Int))) ,
  TT && emp 
|--
  “ (ValuableAlignedHistory x values (i + 1) segments products) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products) ” &&
  “ (ValuableOuterState x values (i + 1) segments products) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_14_3 := by
  change canonical_solver_entail_wit_14_3
  unfold canonical_solver_entail_wit_14_3
  left
  intro values a n x segment base_products products bitmap i v segments old count reaches products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  have ha:=closure_to_no_cut x values i segments base_products products segment v H2 (by omega) H11 H10 H27 (by simpa only[←H16,H22] using H28)
  have ho:=aligned_to_outer x values (i+1) segments products ha
  have hf:=aligned_to_forced x values (i+1) segments products ha
  have hsp :
    (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (segments <= ((i + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (count = ((@Zlength Int) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : (1 <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products) (0 : Int))) ∧ ((Znth k (products) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (ValuableOuterState x values (i + 1) segments (products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (ValuableForcedHistory x values (i + 1) segments (products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (ValuableAlignedHistory x values (i + 1) segments (products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (ValuableBitmap x (products) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨products,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_14_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) ≠ (0 : Int))) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= x) ” &&
  “ (x <= 100000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ (Pre x values) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= segments) ” &&
  “ (segments <= ((i + 1) + 1)) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products_2 (0 : Int))) ∧ ((Znth k products_2 (0 : Int)) <= x))) ” &&
  “ (ValuableOuterState x values (i + 1) segments products_2) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products_2) ” &&
  “ (ValuableAlignedHistory x values (i + 1) segments products_2) ” &&
  “ (ValuableBitmap x products_2 bitmap_2) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_2)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) (PreH22 : ((Z.rem x (Znth i values (0 : Int))) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (ValuableAlignedHistory x values (i + 1) segments products) ” &&
  “ (ValuableForcedHistory x values (i + 1) segments products) ” &&
  “ (ValuableOuterState x values (i + 1) segments products) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_14_4 := by
  change canonical_solver_entail_wit_14_4
  unfold canonical_solver_entail_wit_14_4
  left
  intro values a n x products bitmap i segments count products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  have ha:=skip_no_cut x values i segments products H3 (by omega) H20 H22
  have ho:=aligned_to_outer x values (i+1) segments products ha
  have hf:=aligned_to_forced x values (i+1) segments products ha
  have hsp :
    (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (x <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) (values)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (Pre x values) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (1 <= segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (segments <= ((i + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (count = ((@Zlength Int) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : (1 <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp13 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp14 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k (products) (0 : Int))) ∧ ((Znth k (products) (0 : Int)) <= x))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp16 : (ValuableOuterState x values (i + 1) segments (products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp17 : (ValuableForcedHistory x values (i + 1) segments (products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp18 : (ValuableAlignedHistory x values (i + 1) segments (products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp19 : (ValuableBitmap x (products) (bitmap)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨products,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_15 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) (products_buf : Int) (used : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) ,
  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
|--
  EX products_2 : (List Int), EX bitmap_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments) ” &&
  “ (ValuableAlignedHistory x values n segments products_2) ” &&
  “ (count = ((@Zlength Int) (products_2))) ” &&
  “ (1 <= count) ” &&
  “ (count <= x) ” &&
  “ (((@Zlength Int) (bitmap_2)) = (x + 1)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products_2)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap_2)
) ∨
(
forall (values : (List Int)) (n : Int) (x : Int) (products : (List Int)) (bitmap : (List Int)) (i : Int) (segments : Int) (count : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (values)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (values)))) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH8 : (Pre x values)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (1 <= segments)) (PreH12 : (segments <= (i + 1))) (PreH13 : (count = ((@Zlength Int) (products)))) (PreH14 : (1 <= count)) (PreH15 : (count <= x)) (PreH16 : (((@Zlength Int) (bitmap)) = (x + 1))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> ((1 <= (Znth k products (0 : Int))) ∧ ((Znth k products (0 : Int)) <= x)))) (PreH18 : (ValuableOuterState x values i segments products)) (PreH19 : (ValuableForcedHistory x values i segments products)) (PreH20 : (ValuableAlignedHistory x values i segments products)) (PreH21 : (ValuableBitmap x products bitmap)) ,
  TT && emp 
|--
  “ (ValuableAlignedHistory x values n segments products) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_15 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_goal.solver_entail_wit_15 := by
  change canonical_solver_entail_wit_15
  unfold canonical_solver_entail_wit_15
  left
  intro values a n x products bitmap i segments count products_buf used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  have hie:i=n:=by omega
  have ha:ValuableAlignedHistory x values n segments products:=by simpa only[hie] using H20
  have hs:=aligned_complete x values segments products H8 (by simpa only[H2] using ha)
  have hsp :
    (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count products)
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) bitmap)
    |-- (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg products_buf (0 : Int) count (products))
  ** (naive_C_Rules.IntArray.undef_seg products_buf count (x + 1))
  ** (naive_C_Rules.UCharArray.full used (x + 1) (bitmap)) := by
    try simp only[Int.sub_zero]
    entailer!
  have hp0 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib.Spec  x values segments) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (ValuableAlignedHistory x values n segments (products)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (count = ((@Zlength Int) ((products)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (1 <= count) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (count <= x) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (((@Zlength Int) ((bitmap))) = (x + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,length_snoc,replace_length,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨products,bitmap,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp state hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_proof_manual
