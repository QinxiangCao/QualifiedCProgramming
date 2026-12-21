import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private theorem left_machine (a p:List Int) (n:Int) (hn:Zlength a=n) (hb:n≤100000)
    (hv:∀j,0≤j ∧ j<n→1≤Znth j a 0 ∧ Znth j a 0≤1000000000) (hp:LeftProfilePrefix a p) :
    ∀j,0≤j ∧ j<Zlength p→1≤Znth j p 0 ∧ Znth j p 0≤1000100000 := by
  intro j hj
  have hd:=hp.2.1 j hj
  have hlen:=hp.1.2
  have hh:=hv j (by omega)
  have hu:=left_upper a p 1000000000 hp (fun k hk=>(hv k (by omega)).2) j hj
  omega

private theorem right_machine (a p:List Int) (n:Int) (hn:Zlength a=n) (hb:n≤100000)
    (hv:∀j,0≤j ∧ j<n→1≤Znth j a 0 ∧ Znth j a 0≤1000000000) (hp:RightProfileSuffix a p) :
    ∀j,0≤j ∧ j<Zlength p→1≤Znth j p 0 ∧ Znth j p 0≤1000100000 := by
  intro j hj
  have hd:=hp.2.1 j hj
  have hlen:=hp.1.2
  have hh:=hv (Zlength a-Zlength p+j) (by omega)
  have hu:=right_upper a p 1000000000 hp (fun k hk=>(hv k (by omega)).2) j hj
  omega

private theorem prefix_machine (a inc pre:List Int) (n:Int) (hn:Zlength a=n) (hb:n≤100000)
    (hv:∀j,0≤j ∧ j<n→1≤Znth j a 0 ∧ Znth j a 0≤1000000000)
    (hp:LeftProfilePrefix a inc) (hc:PartialPrefixCosts a inc pre) :
    ∀j,0≤j ∧ j<Zlength pre→0≤Znth j pre 0 ∧ Znth j pre 0≤100010000000000 := by
  have hd:∀j,0≤j ∧ j<Zlength inc→0≤Znth j inc 0-Znth j a 0 ∧ Znth j inc 0-Znth j a 0≤1000100000 := by
    intro j hj
    have hlen:=hp.1.2
    have h0:=hp.2.1 j hj
    have ha:=hv j (by omega)
    have hi:=left_machine a inc n hn hb hv hp j hj
    omega
  intro j hj
  have hh:=prefix_bounds a inc pre 1000100000 hc hd j hj
  have hlen:=hc.1;have hlen':=hc.2.1
  omega

private theorem suffix_machine (a dec suf:List Int) (n:Int) (hn:Zlength a=n) (hl:Zlength dec=n) (hb:n≤100000)
    (hv:∀j,0≤j ∧ j<n→1≤Znth j a 0 ∧ Znth j a 0≤1000000000)
    (hp:RightProfileSuffix a dec) (hc:PartialSuffixCosts a dec suf) :
    ∀j,0≤j ∧ j<Zlength suf→0≤Znth j suf 0 ∧ Znth j suf 0≤100010000000000 := by
  have hd:∀j,0≤j ∧ j<Zlength a→0≤Znth j dec 0-Znth j a 0 ∧ Znth j dec 0-Znth j a 0≤1000100000 := by
    intro j hj
    have h0:=hp.2.1 j (by omega)
    rw[hl,hn,Int.sub_self,Int.zero_add] at h0
    have ha:=hv j (by omega)
    have hi:=right_machine a dec n hn hb hv hp j (by omega)
    omega
  intro j hj
  have hh:=suffix_bounds a dec suf 1000100000 hc (by omega) hd j hj
  have hlen:=hc.1
  omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  (((inc + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** (naive_C_Rules.Int64Array.undef_seg inc 1 n)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full dec n)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
|--
  EX inc_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (inc_values)) = 1) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg inc (0 : Int) 1 inc_values)
  ** (naive_C_Rules.Int64Array.undef_seg inc 1 n)
  ** (naive_C_Rules.Int64Array.undef_full dec n)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc : Int) ,
forall (PreH1 : ((Znth (0 : Int) values (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (0 : Int) values (0 : Int)) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  (((inc + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
|--
  EX inc_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (inc_values)) = 1) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.seg inc (0 : Int) 1 inc_values)
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro values n inc H1 H2 H3 H4 H5 H6
  have hp:=left_single values (by omega)
  have hb:=left_machine values [Znth 0 values 0] n H6.symm H4 H5 hp
  Exists [Znth 0 values 0]
  sep_apply (naive_C_Rules.Int64Array.seg_single inc 0 (Znth 0 values 0))
  entailer!

private noncomputable def canonical_solver_entail_wit_2_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (naive_C_Rules.Int64Array.seg inc (0 : Int) (i + 1) (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg inc (i + 1) n)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full dec n)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (inc_values_2)) = (i + 1)) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg inc (0 : Int) (i + 1) inc_values_2)
  ** (naive_C_Rules.Int64Array.undef_seg inc (i + 1) n)
  ** (naive_C_Rules.Int64Array.undef_full dec n)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= 1000100000))) ” &&
  “ (LeftProfilePrefix values (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_2_1 := by
  change canonical_solver_entail_wit_2_1
  unfold canonical_solver_entail_wit_2_1
  right
  intro values n inc_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  simp only[Int.sub_zero] at H1 ⊢
  have hp:=left_step values inc_values i (Znth i values 0) H10 H9 ⟨H7,by omega⟩ (by omega)
  have hl:Zlength (inc_values++[(Znth i values 0)])=i+1 := by rw[LNDS.snoc_length,H9]
  have hb:=left_machine values (inc_values++[(Znth i values 0)]) n H5.symm H4 H6 hp
  exact ⟨(fun k hk=>hb k (by omega)),hp,hl,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (naive_C_Rules.Int64Array.seg inc (0 : Int) (i + 1) (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg inc (i + 1) n)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.undef_full dec n)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (inc_values_2)) = (i + 1)) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg inc (0 : Int) (i + 1) inc_values_2)
  ** (naive_C_Rules.Int64Array.undef_seg inc (i + 1) n)
  ** (naive_C_Rules.Int64Array.undef_full dec n)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int)) <= 1000100000))) ” &&
  “ (LeftProfilePrefix values (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_2_2 := by
  change canonical_solver_entail_wit_2_2
  unfold canonical_solver_entail_wit_2_2
  right
  intro values n inc_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 state hh
  simp only[Int.sub_zero] at H1 ⊢
  have hp:=left_step values inc_values i (Znth (i-1) inc_values 0+1) H10 H9 ⟨H7,by omega⟩ (by omega)
  have hl:Zlength (inc_values++[(Znth (i-1) inc_values 0+1)])=i+1 := by rw[LNDS.snoc_length,H9]
  have hb:=left_machine values (inc_values++[(Znth (i-1) inc_values 0+1)]) n H5.symm H4 H6 hp
  exact ⟨(fun k hk=>hb k (by omega)),hp,hl,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg inc (0 : Int) i inc_values)
  ** (naive_C_Rules.Int64Array.undef_seg inc i n)
  ** (naive_C_Rules.Int64Array.undef_full dec n)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.undef_full dec n)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro values n inc_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 state hh
  exact ⟨(fun k hk=>H10 k (by omega)),hh.2⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (naive_C_Rules.Int64Array.undef_seg dec (0 : Int) (n - 1))
  ** (((dec + ((n - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (n - 1) values (0 : Int))))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values)) = ((n - (n - 2)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.undef_seg dec (0 : Int) ((n - 2) + 1))
  ** (naive_C_Rules.Int64Array.seg dec ((n - 2) + 1) n dec_values)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (dec : Int) (inc_values : (List Int)) ,
forall (PreH1 : ((Znth (n - 1) values (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (n - 1) values (0 : Int)) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (((dec + ((n - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (n - 1) values (0 : Int))))
|--
  EX dec_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values)) = ((n - (n - 2)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.seg dec ((n - 2) + 1) n dec_values)
)

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  intro values n dec inc_values H1 H2 H3 H4 H5 H6 H7 H8 H9
  have hp:RightProfileSuffix values [Znth (n-1) values 0] := by rw[H5];exact right_single values (by omega)
  have hb:=right_machine values [Znth (n-1) values 0] n H5.symm H4 H6 hp
  have hl:Zlength ([Znth (n-1) values 0]:List Int)=1 := rfl
  have he:(n-2)+1=n-1 := by omega
  rw[he]
  sep_apply (naive_C_Rules.Int64Array.seg_single dec (n-1) (Znth (n-1) values 0))
  have he':n-1+1=n := by omega
  rw[he']
  Exists [Znth (n-1) values 0]
  entailer!

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (naive_C_Rules.Int64Array.undef_seg dec (0 : Int) i)
  ** (((dec + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.seg dec (i + 1) n dec_values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.undef_seg dec (0 : Int) ((i - 1) + 1))
  ** (naive_C_Rules.Int64Array.seg dec ((i - 1) + 1) n dec_values_2)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (dec : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth i values (0 : Int)) >= (-9223372036854775808))) (PreH3 : ((Znth i values (0 : Int)) > ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2))) (PreH13 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH14 : (RightProfileSuffix values dec_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (((dec + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (naive_C_Rules.Int64Array.seg dec (i + 1) n dec_values)
|--
  EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.seg dec ((i - 1) + 1) n dec_values_2)
)

theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  right
  intro values n dec inc_values dec_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  simp only[Int.sub_self] at H1 H2 H3 ⊢
  have hx:(Znth i values 0)=max (Znth (Zlength values-Zlength dec_values-1) values 0) (Znth 0 dec_values 0+1) := by
    have he:Zlength values-Zlength dec_values-1=i := by omega
    rw[he];omega
  have hp:=right_step values dec_values (Znth i values 0) H14 (by omega) hx
  have hl:Zlength ((Znth i values 0)::dec_values)=n-(i-1)-1 := by rw[Zlength_cons,H13];omega
  have hb:=right_machine values ((Znth i values 0)::dec_values) n H7.symm H6 H8 hp
  rw[Int.sub_add_cancel]
  sep_apply (naive_C_Rules.Int64Array.seg_single dec i (Znth i values 0))
  sep_apply (naive_C_Rules.Int64Array.seg_merge_to_seg dec i (i+1) n [(Znth i values 0)] dec_values ⟨by omega,by omega⟩)
  Exists ((Znth i values 0)::dec_values)
  entailer!

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (naive_C_Rules.Int64Array.undef_seg dec (0 : Int) i)
  ** (((dec + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)))
  ** (naive_C_Rules.Int64Array.seg dec (i + 1) n dec_values)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.undef_seg dec (0 : Int) ((i - 1) + 1))
  ** (naive_C_Rules.Int64Array.seg dec ((i - 1) + 1) n dec_values_2)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (dec : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1) <= 9223372036854775807)) (PreH2 : (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1) >= (-9223372036854775808))) (PreH3 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2))) (PreH13 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH14 : (RightProfileSuffix values dec_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (((dec + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)))
  ** (naive_C_Rules.Int64Array.seg dec (i + 1) n dec_values)
|--
  EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.seg dec ((i - 1) + 1) n dec_values_2)
)

theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  right
  intro values n dec inc_values dec_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  simp only[Int.sub_self] at H1 H2 H3 ⊢
  have hx:(Znth 0 dec_values 0+1)=max (Znth (Zlength values-Zlength dec_values-1) values 0) (Znth 0 dec_values 0+1) := by
    have he:Zlength values-Zlength dec_values-1=i := by omega
    rw[he];omega
  have hp:=right_step values dec_values (Znth 0 dec_values 0+1) H14 (by omega) hx
  have hl:Zlength ((Znth 0 dec_values 0+1)::dec_values)=n-(i-1)-1 := by rw[Zlength_cons,H13];omega
  have hb:=right_machine values ((Znth 0 dec_values 0+1)::dec_values) n H7.symm H6 H8 hp
  rw[Int.sub_add_cancel]
  sep_apply (naive_C_Rules.Int64Array.seg_single dec i (Znth 0 dec_values 0+1))
  sep_apply (naive_C_Rules.Int64Array.seg_merge_to_seg dec i (i+1) n [(Znth 0 dec_values 0+1)] dec_values ⟨by omega,by omega⟩)
  Exists ((Znth 0 dec_values 0+1)::dec_values)
  entailer!

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (naive_C_Rules.Int64Array.seg dec (i + 1) n dec_values)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.undef_full pre n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (dec : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (naive_C_Rules.Int64Array.seg dec (i + 1) n dec_values)
|--
  EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (naive_C_Rules.Int64Array.full dec n dec_values_2)
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro values n dec inc_values dec_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have he:i+1=0 := by omega
  have hl:Zlength dec_values=n := by omega
  have hb:∀k,0≤k ∧ k<n→1≤Znth k dec_values 0 ∧ Znth k dec_values 0≤1000100000 := fun k hk=>H13 k (by omega)
  rw[he]
  sep_apply (naive_C_Rules.Int64Array.seg_to_full dec 0 n dec_values)
  simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
  Exists dec_values
  entailer!

private noncomputable def canonical_solver_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) inc_values (0 : Int)) - (Znth (0 : Int) values (0 : Int)))))
  ** (naive_C_Rules.Int64Array.undef_seg pre 1 n)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = 1) ” &&
  “ (PartialPrefixCosts values inc_values_2 pre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) 1 pre_values)
  ** (naive_C_Rules.Int64Array.undef_seg pre 1 n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (pre : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (((Znth (0 : Int) inc_values (0 : Int)) - (Znth (0 : Int) values (0 : Int))) <= 9223372036854775807)) (PreH2 : (((Znth (0 : Int) inc_values (0 : Int)) - (Znth (0 : Int) values (0 : Int))) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) inc_values (0 : Int)) - (Znth (0 : Int) values (0 : Int)))))
|--
  EX pre_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = 1) ” &&
  “ (PartialPrefixCosts values inc_values pre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.seg pre (0 : Int) 1 pre_values)
)

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_7 := by
  change canonical_solver_entail_wit_7
  unfold canonical_solver_entail_wit_7
  right
  intro values n pre inc_values dec_values H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hp:=prefix_initial values inc_values (by omega) (by omega)
  have hb:=prefix_machine values inc_values [Znth 0 inc_values 0-Znth 0 values 0] n H5.symm H4 H6 H8 hp
  have hboth:∀k,0≤k ∧ k<n→((1≤Znth k inc_values 0 ∧ Znth k inc_values 0≤1000100000) ∧ 1≤Znth k dec_values 0) ∧ Znth k dec_values 0≤1000100000 := by
    intro k hk;have h1:=H11 k hk;have h2:=H12 k hk;omega
  sep_apply (naive_C_Rules.Int64Array.seg_single pre 0 (Znth 0 inc_values 0-Znth 0 values 0))
  Exists [Znth 0 inc_values 0-Znth 0 values 0]
  entailer!

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg pre (i + 1) n)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (i + 1)) ” &&
  “ (PartialPrefixCosts values inc_values_2 pre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) (i + 1) pre_values_2)
  ** (naive_C_Rules.Int64Array.undef_seg pre (i + 1) n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))) (0 : Int)) <= 100010000000000))) ” &&
  “ (PartialPrefixCosts values inc_values (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro values n inc_values dec_values pre_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  simp only[Int.sub_zero]
  have hp:=prefix_step values inc_values pre_values i H13 H12 ⟨H10,by omega⟩
  have hl:Zlength (pre_values++[Znth (i-1) pre_values 0+(Znth i inc_values 0-Znth i values 0)])=i+1 := by rw[LNDS.snoc_length,H12]
  have hb:=prefix_machine values inc_values _ n H4.symm H3 H5 H7 hp
  exact ⟨(fun k hk=>hb k (by omega)),hp,hl,hh.2⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.seg pre (0 : Int) i pre_values)
  ** (naive_C_Rules.Int64Array.undef_seg pre i n)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.full pre n pre_values_2)
  ** (naive_C_Rules.Int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ” &&
  “ (PrefixCosts values inc_values pre_values) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  intro values n inc_values dec_values pre_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hp:=prefix_full values inc_values pre_values H13 (by omega)
  refine ⟨?_,hp,hh.2⟩
  intro k hk
  have h1:=H14 k hk;have h2:=H15 k (by omega);omega

private noncomputable def canonical_solver_entail_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.undef_seg suf (0 : Int) (n - 1))
  ** (((suf + ((n - 1) * sizeof(INT64)))) # Int64 |-> (((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int)))))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n - (n - 2)) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values_2 suf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.full pre n pre_values_2)
  ** (naive_C_Rules.Int64Array.undef_seg suf (0 : Int) ((n - 2) + 1))
  ** (naive_C_Rules.Int64Array.seg suf ((n - 2) + 1) n suf_values)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int))) <= 9223372036854775807)) (PreH2 : (((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int))) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (((suf + ((n - 1) * sizeof(INT64)))) # Int64 |-> (((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int)))))
|--
  EX suf_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n - (n - 2)) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values suf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.seg suf ((n - 2) + 1) n suf_values)
)

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_10 := by
  change canonical_solver_entail_wit_10
  unfold canonical_solver_entail_wit_10
  right
  intro values n suf inc_values dec_values pre_values H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hp:PartialSuffixCosts values dec_values [Znth (n-1) dec_values 0-Znth (n-1) values 0] := by rw[H5];exact suffix_initial values dec_values (by omega) (by omega)
  have hb:=suffix_machine values dec_values _ n H5.symm H9 H4 H6 H10 hp
  have hl:Zlength ([Znth (n-1) dec_values 0-Znth (n-1) values 0]:List Int)=1 := rfl
  rw[show n-2+1=n-1 by omega]
  sep_apply (naive_C_Rules.Int64Array.seg_single suf (n-1) (Znth (n-1) dec_values 0-Znth (n-1) values 0))
  rw[show n-1+1=n by omega]
  Exists [Znth (n-1) dec_values 0-Znth (n-1) values 0]
  entailer!

private noncomputable def canonical_solver_entail_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.undef_seg suf (0 : Int) i)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.seg suf (i + 1) n suf_values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values_2 suf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values_2)))) -> (((0 : Int) <= (Znth k suf_values_2 (0 : Int))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.full pre n pre_values_2)
  ** (naive_C_Rules.Int64Array.undef_seg suf (0 : Int) ((i - 1) + 1))
  ** (naive_C_Rules.Int64Array.seg suf ((i - 1) + 1) n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 9223372036854775807)) (PreH2 : (((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) >= (-9223372036854775808))) (PreH3 : (i >= (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : ((-1) <= i)) (PreH15 : (i <= (n - 2))) (PreH16 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH17 : (PartialSuffixCosts values dec_values suf_values)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (((suf + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))))
  ** (naive_C_Rules.Int64Array.seg suf (i + 1) n suf_values)
|--
  EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values suf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values_2)))) -> (((0 : Int) <= (Znth k suf_values_2 (0 : Int))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.seg suf ((i - 1) + 1) n suf_values_2)
)

theorem proof_of_solver_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_11 := by
  change canonical_solver_entail_wit_11
  unfold canonical_solver_entail_wit_11
  right
  intro values n suf inc_values dec_values pre_values suf_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  simp only[Int.sub_self] at H1 H2 ⊢
  let x:=Znth 0 suf_values 0+(Znth i dec_values 0-Znth i values 0)
  have hp:=suffix_step values dec_values suf_values i H17 (by omega) (by omega) ⟨H3,by omega⟩
  have hl:Zlength (x::suf_values)=n-(i-1)-1 := by rw[Zlength_cons,H16];omega
  have hb:=suffix_machine values dec_values (x::suf_values) n H6.symm H10 H5 H7 H11 hp
  rw[Int.sub_add_cancel]
  sep_apply (naive_C_Rules.Int64Array.seg_single suf i x)
  sep_apply (naive_C_Rules.Int64Array.seg_merge_to_seg suf i (i+1) n [x] suf_values ⟨by omega,by omega⟩)
  Exists (x::suf_values)
  entailer!

private noncomputable def canonical_solver_entail_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
  ** (naive_C_Rules.Int64Array.undef_seg suf (0 : Int) (i + 1))
  ** (naive_C_Rules.Int64Array.seg suf (i + 1) n suf_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.full pre n pre_values_2)
  ** (naive_C_Rules.Int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.seg suf (i + 1) n suf_values)
|--
  EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full suf n suf_values_2)
)

theorem proof_of_solver_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_12 := by
  change canonical_solver_entail_wit_12
  unfold canonical_solver_entail_wit_12
  right
  intro values n suf inc_values dec_values pre_values suf_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have he:i+1=0 := by omega
  have hl:Zlength suf_values=n := by omega
  have hp:=suffix_full values dec_values suf_values H15 (by omega)
  have hb:∀k,0≤k ∧ k<n→((((((1≤Znth k inc_values 0 ∧ Znth k inc_values 0≤1000100000) ∧ 1≤Znth k dec_values 0) ∧ Znth k dec_values 0≤1000100000) ∧ 0≤Znth k pre_values 0) ∧ Znth k pre_values 0≤100010000000000) ∧ 0≤Znth k suf_values 0) ∧ Znth k suf_values 0≤100010000000000 := by
    intro k hk;have h1:=H16 k hk;have h2:=H17 k (by omega);omega
  rw[he]
  sep_apply (naive_C_Rules.Int64Array.seg_to_full suf 0 n suf_values)
  simp only[Int.zero_mul,Int.add_zero,Int.sub_zero]
  Exists suf_values
  entailer!

private noncomputable def canonical_solver_entail_wit_13 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : (((@Zlength Int) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
  ** (naive_C_Rules.Int64Array.full suf n suf_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (0 : Int) (-1)) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.full pre n pre_values_2)
  ** (naive_C_Rules.Int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : (((@Zlength Int) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (0 : Int) (-1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_13 := by
  change canonical_solver_entail_wit_13
  unfold canonical_solver_entail_wit_13
  right
  intro values n inc_values dec_values pre_values suf_values H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  exact ⟨Or.inl ⟨rfl,rfl⟩,hh.2⟩

private noncomputable def canonical_solver_entail_wit_14_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full suf n suf_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.full pre n pre_values_2)
  ** (naive_C_Rules.Int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_14_1 := by
  change canonical_solver_entail_wit_14_1
  unfold canonical_solver_entail_wit_14_1
  right
  intro values n inc_values dec_values pre_values suf_values i best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  have hnon:∀k,0≤k ∧ k<i+1→0≤PeakCostValue values inc_values dec_values pre_values suf_values k := by
    intro k hk
    exact peak_nonneg values inc_values dec_values pre_values suf_values k (by omega) (by omega) H9 H11 H13 H15 (by omega)
  have hi:=hnon i ⟨by omega,by omega⟩
  have hs:=best_take values inc_values dec_values pre_values suf_values i best H18 ⟨by omega,by omega⟩ (fun k hk=>hnon k (by omega)) (Or.inl H1)
  have hval:=H21 i ⟨by omega,by omega⟩
  have hdom:=H9.2.1 i (by omega)
  have hdomr:=H11.2.1 i (by omega)
  rw[H10,←H6,Int.sub_self,Int.zero_add] at hdomr
  have hu:=peak_upper values inc_values dec_values pre_values suf_values i 100010000000000 hdom hdomr (by omega) (by omega)
  unfold PeakCostValue at hi hs hu
  rw[max_eq_right H2] at hi hs hu
  exact ⟨hu,(by change (-1:Int)≤_;omega),hs,hh.2⟩

private noncomputable def canonical_solver_entail_wit_14_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full suf n suf_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.full pre n pre_values_2)
  ** (naive_C_Rules.Int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_14_2 := by
  change canonical_solver_entail_wit_14_2
  unfold canonical_solver_entail_wit_14_2
  right
  intro values n inc_values dec_values pre_values suf_values i best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  have hnon:∀k,0≤k ∧ k<i+1→0≤PeakCostValue values inc_values dec_values pre_values suf_values k := by
    intro k hk
    exact peak_nonneg values inc_values dec_values pre_values suf_values k (by omega) (by omega) H9 H11 H13 H15 (by omega)
  have hi:=hnon i ⟨by omega,by omega⟩
  have hs:=best_take values inc_values dec_values pre_values suf_values i best H18 ⟨by omega,by omega⟩ (fun k hk=>hnon k (by omega)) (Or.inl H1)
  have hval:=H21 i ⟨by omega,by omega⟩
  have hdom:=H9.2.1 i (by omega)
  have hdomr:=H11.2.1 i (by omega)
  rw[H10,←H6,Int.sub_self,Int.zero_add] at hdomr
  have hu:=peak_upper values inc_values dec_values pre_values suf_values i 100010000000000 hdom hdomr (by omega) (by omega)
  unfold PeakCostValue at hi hs hu
  rw[max_eq_left (show Znth i dec_values 0≤Znth i inc_values 0 by omega)] at hi hs hu
  exact ⟨hu,(by change (-1:Int)≤_;omega),hs,hh.2⟩

private noncomputable def canonical_solver_entail_wit_14_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full suf n suf_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.full pre n pre_values_2)
  ** (naive_C_Rules.Int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_14_3 := by
  change canonical_solver_entail_wit_14_3
  unfold canonical_solver_entail_wit_14_3
  right
  intro values n inc_values dec_values pre_values suf_values i best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 state hh
  have hnon:∀k,0≤k ∧ k<i+1→0≤PeakCostValue values inc_values dec_values pre_values suf_values k := by
    intro k hk
    exact peak_nonneg values inc_values dec_values pre_values suf_values k (by omega) (by omega) H10 H12 H14 H16 (by omega)
  have hi:=hnon i ⟨by omega,by omega⟩
  have hs:=best_take values inc_values dec_values pre_values suf_values i best H19 ⟨by omega,by omega⟩ (fun k hk=>hnon k (by omega)) (Or.inr (by unfold PeakCostValue;rw[max_eq_left (show Znth i dec_values 0≤Znth i inc_values 0 by omega)];omega))
  unfold PeakCostValue at hi hs
  rw[max_eq_left (show Znth i dec_values 0≤Znth i inc_values 0 by omega)] at hi hs
  exact ⟨(by change (-1:Int)≤_;omega),hs,hh.2⟩

private noncomputable def canonical_solver_entail_wit_14_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full suf n suf_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.full pre n pre_values_2)
  ** (naive_C_Rules.Int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_14_4 := by
  change canonical_solver_entail_wit_14_4
  unfold canonical_solver_entail_wit_14_4
  right
  intro values n inc_values dec_values pre_values suf_values i best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 state hh
  have hnon:∀k,0≤k ∧ k<i+1→0≤PeakCostValue values inc_values dec_values pre_values suf_values k := by
    intro k hk
    exact peak_nonneg values inc_values dec_values pre_values suf_values k (by omega) (by omega) H10 H12 H14 H16 (by omega)
  have hi:=hnon i ⟨by omega,by omega⟩
  have hs:=best_take values inc_values dec_values pre_values suf_values i best H19 ⟨by omega,by omega⟩ (fun k hk=>hnon k (by omega)) (Or.inr (by unfold PeakCostValue;rw[max_eq_right H3];omega))
  unfold PeakCostValue at hi hs
  rw[max_eq_right H3] at hi hs
  exact ⟨(by change (-1:Int)≤_;omega),hs,hh.2⟩

private noncomputable def canonical_solver_entail_wit_14_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full suf n suf_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.full pre n pre_values_2)
  ** (naive_C_Rules.Int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) best) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_14_5 := by
  change canonical_solver_entail_wit_14_5
  unfold canonical_solver_entail_wit_14_5
  right
  intro values n inc_values dec_values pre_values suf_values i best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 state hh
  have hnon:∀k,0≤k ∧ k<i+1→0≤PeakCostValue values inc_values dec_values pre_values suf_values k := by
    intro k hk
    exact peak_nonneg values inc_values dec_values pre_values suf_values k (by omega) (by omega) H10 H12 H14 H16 (by omega)
  have hi:=hnon i ⟨by omega,by omega⟩
  have hs:=best_keep values inc_values dec_values pre_values suf_values i best H19 ⟨H17,by omega⟩ H2 (by unfold PeakCostValue;rw[max_eq_left (show Znth i dec_values 0≤Znth i inc_values 0 by omega)];exact H1)
  exact ⟨hs,hh.2⟩

private noncomputable def canonical_solver_entail_wit_14_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full suf n suf_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values_2)
  ** (naive_C_Rules.Int64Array.full dec n dec_values_2)
  ** (naive_C_Rules.Int64Array.full pre n pre_values_2)
  ** (naive_C_Rules.Int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) best) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_14_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_entail_wit_14_6 := by
  change canonical_solver_entail_wit_14_6
  unfold canonical_solver_entail_wit_14_6
  right
  intro values n inc_values dec_values pre_values suf_values i best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 state hh
  have hnon:∀k,0≤k ∧ k<i+1→0≤PeakCostValue values inc_values dec_values pre_values suf_values k := by
    intro k hk
    exact peak_nonneg values inc_values dec_values pre_values suf_values k (by omega) (by omega) H10 H12 H14 H16 (by omega)
  have hi:=hnon i ⟨by omega,by omega⟩
  have hs:=best_keep values inc_values dec_values pre_values suf_values i best H19 ⟨H17,by omega⟩ H2 (by unfold PeakCostValue;rw[max_eq_right H3];exact H1)
  exact ⟨hs,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : (((@Zlength Int) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
  ** (naive_C_Rules.Int64Array.full suf n suf_values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib.Spec  values best) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.Int64Array.full_shape inc n)
  ** (naive_C_Rules.Int64Array.full_shape dec n)
  ** (naive_C_Rules.Int64Array.full_shape pre n)
  ** (naive_C_Rules.Int64Array.full_shape suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : (((@Zlength Int) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (naive_C_Rules.Int64Array.full inc n inc_values)
  ** (naive_C_Rules.Int64Array.full dec n dec_values)
  ** (naive_C_Rules.Int64Array.full pre n pre_values)
  ** (naive_C_Rules.Int64Array.full suf n suf_values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib.Spec  values best) ”
  &&  (naive_C_Rules.Int64Array.full_shape inc n)
  ** (naive_C_Rules.Int64Array.full_shape dec n)
  ** (naive_C_Rules.Int64Array.full_shape pre n)
  ** (naive_C_Rules.Int64Array.full_shape suf n)
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro values n inc dec pre suf inc_values dec_values pre_values suf_values i best H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have he:i=Zlength values := by omega
  rw[he] at H16
  have hp:=best_result values inc_values dec_values pre_values suf_values best (by omega) (by omega) (by omega) H7 H9 H11 H13 H16
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape inc n inc_values)
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape dec n dec_values)
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape pre n pre_values)
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape suf n suf_values)
  entailer!

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_proof_manual
