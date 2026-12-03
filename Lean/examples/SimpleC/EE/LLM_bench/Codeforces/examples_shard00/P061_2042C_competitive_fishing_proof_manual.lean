import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private theorem read_char (f:List Int) (i:Int) (hi:0≤i ∧ i<Zlength f) : Znth i (f++[0]) 0=Znth i f 0 := ListLib.app_Znth1 0 f [0] i hi
private theorem init_array (a n:Int) : naive_C_Rules.IntArray.undef_full a n |-- naive_C_Rules.IntArray.undef_seg a 0 n ** naive_C_Rules.IntArray.seg a n n [] := by
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg a n)
  rel_rw [naive_C_Rules.IntArray.seg_empty a n n]
  entailer!

private noncomputable def canonical_solver_entail_wit_1_1 : Prop :=
(
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_full retval (n - 1))
|--
  EX built_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ ((-n) <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (built_gains)) = ((n - (n - 2)) - 2)) ” &&
  “ (GainBuildState f ((n - 2) + 1) built_gains 1) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) ((n - 2) + 1))
  ** (naive_C_Rules.IntArray.seg retval ((n - 2) + 1) (n - 1) built_gains)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  (naive_C_Rules.IntArray.undef_full retval (n - 1))
|--
  EX built_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ ((-n) <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (built_gains)) = ((n - (n - 2)) - 2)) ” &&
  “ (GainBuildState f ((n - 2) + 1) built_gains 1) ”
  &&  (naive_C_Rules.IntArray.undef_seg retval (0 : Int) ((n - 2) + 1))
  ** (naive_C_Rules.IntArray.seg retval ((n - 2) + 1) (n - 1) built_gains)
)

theorem proof_of_solver_entail_wit_1_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal.solver_entail_wit_1_1 := by
  change canonical_solver_entail_wit_1_1
  unfold canonical_solver_entail_wit_1_1
  right
  intro f n k retval H1 H2 H3 H4 H5 H6 H7 H8 state hh
  rw[read_char f (n-1) (by omega)] at H1
  have hv:FishingValue (Znth (n-1) f 0)=1 := by unfold FishingValue;rw[if_pos H1]
  have hs:GainBuildState f ((n-2)+1) [] 1 := by
    have hs0:=build_initial f (by omega : 1≤Zlength f)
    rw[←H8,hv] at hs0
    convert hs0 using 1 <;> omega
  have he:(n-2)+1=n-1 := by omega
  rw[he] at hs ⊢
  exact ⟨[],(by change 2≤n;omega),(by change n≤200000;omega),H5,H6,H8.symm,(fun j hj=>H7 j (by omega)),(by change -1≤n-2;omega),(by exact le_refl _),(by change -n≤1;omega),(by change 1≤n;omega),(by change (0:Int)=(n-(n-2))-2;omega),hs,init_array retval (n-1) state hh⟩

private noncomputable def canonical_solver_entail_wit_1_2 : Prop :=
(
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_full retval (n - 1))
|--
  EX built_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ ((-n) <= (-1)) ” &&
  “ ((-1) <= n) ” &&
  “ (((@Zlength Int) (built_gains)) = ((n - (n - 2)) - 2)) ” &&
  “ (GainBuildState f ((n - 2) + 1) built_gains (-1)) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) ((n - 2) + 1))
  ** (naive_C_Rules.IntArray.seg retval ((n - 2) + 1) (n - 1) built_gains)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : ((Znth (n - 1) (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (2 <= ((@Zlength Int) (f)))) (PreH4 : (((@Zlength Int) (f)) <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (f)))) -> (((Znth i f (0 : Int)) = 48) ∨ ((Znth i f (0 : Int)) = 49)))) (PreH8 : (n = ((@Zlength Int) (f)))) ,
  (naive_C_Rules.IntArray.undef_full retval (n - 1))
|--
  EX built_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ ((-n) <= (-1)) ” &&
  “ ((-1) <= n) ” &&
  “ (((@Zlength Int) (built_gains)) = ((n - (n - 2)) - 2)) ” &&
  “ (GainBuildState f ((n - 2) + 1) built_gains (-1)) ”
  &&  (naive_C_Rules.IntArray.undef_seg retval (0 : Int) ((n - 2) + 1))
  ** (naive_C_Rules.IntArray.seg retval ((n - 2) + 1) (n - 1) built_gains)
)

theorem proof_of_solver_entail_wit_1_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal.solver_entail_wit_1_2 := by
  change canonical_solver_entail_wit_1_2
  unfold canonical_solver_entail_wit_1_2
  right
  intro f n k retval H1 H2 H3 H4 H5 H6 H7 H8 state hh
  rw[read_char f (n-1) (by omega)] at H1
  have hv:FishingValue (Znth (n-1) f 0)=(-1) := by unfold FishingValue;rw[if_neg H1]
  have hs:GainBuildState f ((n-2)+1) [] (-1) := by
    have hs0:=build_initial f (by omega : 1≤Zlength f)
    rw[←H8,hv] at hs0
    convert hs0 using 1 <;> omega
  have he:(n-2)+1=n-1 := by omega
  rw[he] at hs ⊢
  exact ⟨[],(by change 2≤n;omega),(by change n≤200000;omega),H5,H6,H8.symm,(fun j hj=>H7 j (by omega)),(by change -1≤n-2;omega),(by exact le_refl _),(by change -n≤(-1);omega),(by change (-1)≤n;omega),(by change (0:Int)=(n-(n-2))-2;omega),hs,init_array retval (n-1) state hh⟩

private noncomputable def canonical_solver_entail_wit_2_1 : Prop :=
(
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** (naive_C_Rules.IntArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX built_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ ((-n) <= (sum + 1)) ” &&
  “ ((sum + 1) <= n) ” &&
  “ (((@Zlength Int) (built_gains_2)) = ((n - (i - 1)) - 2)) ” &&
  “ (GainBuildState f ((i - 1) + 1) built_gains_2 (sum + 1)) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg gain (0 : Int) ((i - 1) + 1))
  ** (naive_C_Rules.IntArray.seg gain ((i - 1) + 1) (n - 1) built_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (sum <= INT_MAX)) (PreH2 : (sum >= INT_MIN)) (PreH3 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : (i >= (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength Int) (f)) = n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2))) (PreH13 : ((-n) <= sum)) (PreH14 : (sum <= n)) (PreH15 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH16 : (GainBuildState f (i + 1) built_gains sum)) ,
  (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** (naive_C_Rules.IntArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX built_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ ((-n) <= (sum + 1)) ” &&
  “ ((sum + 1) <= n) ” &&
  “ (((@Zlength Int) (built_gains_2)) = ((n - (i - 1)) - 2)) ” &&
  “ (GainBuildState f ((i - 1) + 1) built_gains_2 (sum + 1)) ”
  &&  (naive_C_Rules.IntArray.seg gain ((i - 1) + 1) (n - 1) built_gains_2)
)

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal.solver_entail_wit_2_1 := by
  change canonical_solver_entail_wit_2_1
  unfold canonical_solver_entail_wit_2_1
  right
  intro f n k built_gains i sum gain H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 state hh
  rw[read_char f i (by omega)] at H3
  have hv:FishingValue (Znth i f 0)=1 := by unfold FishingValue;rw[if_pos H3]
  have hs:=build_step f built_gains i sum (by omega) H16
  rw[hv] at hs
  have hb:=suffix_bounds f i (by omega)
  rw[←hs.2] at hb
  have he:(i-1)+1=i := by omega
  rw[he]
  exact ⟨sum::built_gains,H5,H6,H7,H8,H9,H10,(by change -1≤i-1;omega),(by change i-1≤n-2;omega),(by change -n≤sum+1;omega),(by change sum+1≤n;omega),(by change Zlength (sum::built_gains)=_;rw[Zlength_cons];omega),hs,hh⟩

private noncomputable def canonical_solver_entail_wit_2_2 : Prop :=
(
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH14 : (GainBuildState f (i + 1) built_gains sum)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg gain (0 : Int) i)
  ** (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** (naive_C_Rules.IntArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX built_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ ((-n) <= (sum + (-1))) ” &&
  “ ((sum + (-1)) <= n) ” &&
  “ (((@Zlength Int) (built_gains_2)) = ((n - (i - 1)) - 2)) ” &&
  “ (GainBuildState f ((i - 1) + 1) built_gains_2 (sum + (-1))) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg gain (0 : Int) ((i - 1) + 1))
  ** (naive_C_Rules.IntArray.seg gain ((i - 1) + 1) (n - 1) built_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (sum <= INT_MAX)) (PreH2 : (sum >= INT_MIN)) (PreH3 : ((Znth i (f ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i >= (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (1 <= k)) (PreH8 : (k <= 1000000000)) (PreH9 : (((@Zlength Int) (f)) = n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2))) (PreH13 : ((-n) <= sum)) (PreH14 : (sum <= n)) (PreH15 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH16 : (GainBuildState f (i + 1) built_gains sum)) ,
  (((gain + (i * sizeof(INT)))) # Int |-> (sum))
  ** (naive_C_Rules.IntArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX built_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ ((-n) <= (sum + (-1))) ” &&
  “ ((sum + (-1)) <= n) ” &&
  “ (((@Zlength Int) (built_gains_2)) = ((n - (i - 1)) - 2)) ” &&
  “ (GainBuildState f ((i - 1) + 1) built_gains_2 (sum + (-1))) ”
  &&  (naive_C_Rules.IntArray.seg gain ((i - 1) + 1) (n - 1) built_gains_2)
)

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal.solver_entail_wit_2_2 := by
  change canonical_solver_entail_wit_2_2
  unfold canonical_solver_entail_wit_2_2
  right
  intro f n k built_gains i sum gain H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 state hh
  rw[read_char f i (by omega)] at H3
  have hv:FishingValue (Znth i f 0)=(-1) := by unfold FishingValue;rw[if_neg H3]
  have hs:=build_step f built_gains i sum (by omega) H16
  rw[hv] at hs
  have hb:=suffix_bounds f i (by omega)
  rw[←hs.2] at hb
  have he:(i-1)+1=i := by omega
  rw[he]
  exact ⟨sum::built_gains,H5,H6,H7,H8,H9,H10,(by change -1≤i-1;omega),(by change i-1≤n-2;omega),(by change -n≤sum+(-1);omega),(by change sum+(-1)≤n;omega),(by change Zlength (sum::built_gains)=_;rw[Zlength_cons];omega),hs,hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
(
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH13 : (GainBuildState f (i + 1) built_gains sum)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg gain (0 : Int) (i + 1))
  ** (naive_C_Rules.IntArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX canonical_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ (((@Zlength Int) (canonical_gains)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n))) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ (GainBuildState f (0 : Int) canonical_gains sum) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full gain (n - 1) canonical_gains)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (built_gains : (List Int)) (i : Int) (sum : Int) (gain : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : ((-n) <= sum)) (PreH11 : (sum <= n)) (PreH12 : (((@Zlength Int) (built_gains)) = ((n - i) - 2))) (PreH13 : (GainBuildState f (i + 1) built_gains sum)) ,
  (naive_C_Rules.IntArray.seg gain (i + 1) (n - 1) built_gains)
|--
  EX canonical_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ (((@Zlength Int) (canonical_gains)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j canonical_gains (0 : Int))) ∧ ((Znth j canonical_gains (0 : Int)) <= n))) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ (GainBuildState f (0 : Int) canonical_gains sum) ”
  &&  (naive_C_Rules.IntArray.full gain (n - 1) canonical_gains)
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro f n k built_gains i sum gain H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have he:i+1=0 := by omega
  rw[he] at H13 hh
  have hdone:=build_done f built_gains sum (by omega) H13
  have hb:∀j,0≤j ∧ j<n-1→-n≤Znth j built_gains 0 ∧ Znth j built_gains 0≤n := by
    intro j hj
    rw[hdone,←H6]
    exact gains_bounds f j (by omega)
  exact ⟨built_gains,H2,H3,H4,H5,H6,H7,(by change Zlength built_gains=n-1;omega),hb,H10,H11,H13,hh⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  (
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (contents : (List Int)) (sum : Int) (gain : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation contents sorted)) (PreH2 : (decreasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = (n - 1))) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength Int) (f)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH10 : (((@Zlength Int) (contents)) = (n - 1))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j contents (0 : Int))) ∧ ((Znth j contents (0 : Int)) <= n)))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : (GainBuildState f (0 : Int) contents sum)) ,
  (naive_C_Rules.IntArray.full gain (n - 1) sorted)
  ** (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX sorted_gains : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ (((@Zlength Int) (sorted_gains)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n))) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ (PreparedGains f sorted_gains) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full gain (n - 1) sorted_gains)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (contents : (List Int)) (sum : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation contents sorted)) (PreH2 : (decreasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = (n - 1))) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 1000000000)) (PreH8 : (((@Zlength Int) (f)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH10 : (((@Zlength Int) (contents)) = (n - 1))) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j contents (0 : Int))) ∧ ((Znth j contents (0 : Int)) <= n)))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : (GainBuildState f (0 : Int) contents sum)) ,
  TT && emp 
|--
  “ (PreparedGains f sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= n))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro f n k contents sum sorted H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 state hh
  have he:=build_done f contents sum (by omega) H14
  have hp:PreparedGains f sorted := ⟨by rw[←he];exact H1,H2⟩
  have hb:=Basket.permutation_bounds contents sorted (-n) n H1 (fun j hj=>H11 j (by omega))
  exact ⟨hp,(fun j hj=>hb j (by omega)),hh.2⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
(
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (sum : Int) (gain : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full gain (n - 1) sorted_gains)
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((-1) = (-1)) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains_2 (0 : Int))) ∧ ((Znth j sorted_gains_2 (0 : Int)) <= n))) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (GainSearchState k sorted_gains_2 (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full gain (n - 1) sorted_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (sorted_gains : (List Int)) (sum : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (((@Zlength Int) (f)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH7 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH9 : ((-n) <= sum)) (PreH10 : (sum <= n)) (PreH11 : (PreparedGains f sorted_gains)) ,
  TT && emp 
|--
  “ (GainSearchState k sorted_gains (0 : Int) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  intro f n k sorted_gains sum H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  exact ⟨search_initial k sorted_gains H3,hh.2⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
(
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) < k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  (naive_C_Rules.IntArray.full gain (n - 1) sorted_gains)
  ** (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ (ans = (-1)) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= (cur + (Znth i sorted_gains (0 : Int)))) ” &&
  “ ((cur + (Znth i sorted_gains (0 : Int))) <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains_2 (0 : Int))) ∧ ((Znth j sorted_gains_2 (0 : Int)) <= n))) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (GainSearchState k sorted_gains_2 (i + 1) (cur + (Znth i sorted_gains (0 : Int)))) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full gain (n - 1) sorted_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) < k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  TT && emp 
|--
  “ (GainSearchState k sorted_gains (i + 1) (cur + (Znth i sorted_gains (0 : Int)))) ” &&
  “ ((-40000000000) <= (cur + (Znth i sorted_gains (0 : Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro f n k sorted_gains i ans sum cur H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 state hh
  have hs:=search_step k i cur sorted_gains (by omega) H19 H1
  have hb:=next_bounds sorted_gains k n i cur ⟨by omega,H4⟩ H16 (by omega) H19 (fun j hj=>H17 j (by omega))
  exact ⟨hs,hb.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_7_1 : Prop :=
(
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (ans = (-1))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : ((-40000000000) <= cur)) (PreH14 : (cur <= 40000000000)) (PreH15 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH17 : (PreparedGains f sorted_gains)) (PreH18 : (GainSearchState k sorted_gains i cur)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full gain (n - 1) sorted_gains)
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= ans) ” &&
  “ (ans <= n) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= cur) ” &&
  “ (cur <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (FishingSearchResult k f sorted_gains_2 ans) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f ans) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full gain ((@Zlength Int) (sorted_gains_2)) sorted_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : (i >= (n - 1))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (((@Zlength Int) (f)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (ans = (-1))) (PreH11 : ((-n) <= sum)) (PreH12 : (sum <= n)) (PreH13 : ((-40000000000) <= cur)) (PreH14 : (cur <= 40000000000)) (PreH15 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH17 : (PreparedGains f sorted_gains)) (PreH18 : (GainSearchState k sorted_gains i cur)) ,
  (naive_C_Rules.IntArray.full gain (n - 1) sorted_gains)
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= ans) ” &&
  “ (ans <= n) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= cur) ” &&
  “ (cur <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (FishingSearchResult k f sorted_gains_2 ans) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f ans) ”
  &&  (naive_C_Rules.IntArray.full gain ((@Zlength Int) (sorted_gains_2)) sorted_gains_2)
)

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal.solver_entail_wit_7_1 := by
  change canonical_solver_entail_wit_7_1
  unfold canonical_solver_entail_wit_7_1
  right
  intro f n k sorted_gains i ans sum cur gain H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 state hh
  have hi:i=Zlength sorted_gains := by omega
  rw[hi] at H18
  have hr:FishingSearchResult k f sorted_gains ans := by rw[H10];exact search_exhausted f sorted_gains k cur H18
  have hspec:=result_spec k ans f sorted_gains (by omega) H4 H17 hr
  rw[←H15] at hh
  exact ⟨sorted_gains,H2,H3,H4,H5,H6,H7,(by change -1≤ans;omega),(by change ans≤n;omega),H11,H12,H13,H14,H15,H17,hr,hspec,hh⟩

private noncomputable def canonical_solver_entail_wit_7_2 : Prop :=
(
forall (f : (List Int)) (s : Int) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) >= k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  (naive_C_Rules.IntArray.full gain (n - 1) sorted_gains)
  ** (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i + 2)) ” &&
  “ ((i + 2) <= n) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= (cur + (Znth i sorted_gains (0 : Int)))) ” &&
  “ ((cur + (Znth i sorted_gains (0 : Int))) <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (FishingSearchResult k f sorted_gains_2 (i + 2)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f (i + 2)) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (f ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.full gain ((@Zlength Int) (sorted_gains_2)) sorted_gains_2)
) ∨
(
forall (f : (List Int)) (n : Int) (k : Int) (sorted_gains : (List Int)) (i : Int) (ans : Int) (sum : Int) (cur : Int) (gain : Int) ,
forall (PreH1 : ((cur + (Znth i sorted_gains (0 : Int))) >= k)) (PreH2 : (i < (n - 1))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (((@Zlength Int) (f)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (ans = (-1))) (PreH12 : ((-n) <= sum)) (PreH13 : (sum <= n)) (PreH14 : ((-40000000000) <= cur)) (PreH15 : (cur <= 40000000000)) (PreH16 : (((@Zlength Int) (sorted_gains)) = (n - 1))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (n - 1))) -> (((-n) <= (Znth j sorted_gains (0 : Int))) ∧ ((Znth j sorted_gains (0 : Int)) <= n)))) (PreH18 : (PreparedGains f sorted_gains)) (PreH19 : (GainSearchState k sorted_gains i cur)) ,
  (naive_C_Rules.IntArray.full gain (n - 1) sorted_gains)
|--
  EX sorted_gains_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (((@Zlength Int) (f)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j f (0 : Int)) = 48) ∨ ((Znth j f (0 : Int)) = 49))) ” &&
  “ ((-1) <= (i + 2)) ” &&
  “ ((i + 2) <= n) ” &&
  “ ((-n) <= sum) ” &&
  “ (sum <= n) ” &&
  “ ((-40000000000) <= (cur + (Znth i sorted_gains (0 : Int)))) ” &&
  “ ((cur + (Znth i sorted_gains (0 : Int))) <= 40000000000) ” &&
  “ (((@Zlength Int) (sorted_gains_2)) = (n - 1)) ” &&
  “ (PreparedGains f sorted_gains_2) ” &&
  “ (FishingSearchResult k f sorted_gains_2 (i + 2)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.Spec  k f (i + 2)) ”
  &&  (naive_C_Rules.IntArray.full gain ((@Zlength Int) (sorted_gains_2)) sorted_gains_2)
)

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_goal.solver_entail_wit_7_2 := by
  change canonical_solver_entail_wit_7_2
  unfold canonical_solver_entail_wit_7_2
  right
  intro f n k sorted_gains i ans sum cur gain H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 state hh
  have hr:=search_success f sorted_gains k i cur (by omega) (by omega) H19 H1
  have hspec:=result_spec k (i+2) f sorted_gains (by omega) H5 H18 hr
  have hb:=next_bounds sorted_gains k n i cur ⟨by omega,H4⟩ H16 (by omega) H19 (fun j hj=>H17 j (by omega))
  rw[←H16] at hh
  exact ⟨sorted_gains,H3,H4,H5,H6,H7,H8,(by change -1≤i+2;omega),(by change i+2≤n;omega),H12,H13,hb.1,hb.2,H16,H18,hr,hspec,hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_proof_manual
