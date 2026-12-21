import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_goal
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private noncomputable def canonical_solver_entail_wit_1 : Prop :=

  (
forall (n : Int) (out : Int) ,
forall (PreH1 : ((Z.land n 1) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  (naive_C_Rules.IntArray.undef_full out (3 * n))
|--
  EX a : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (IdentityRange (0 : Int) a) ”
  &&  (naive_C_Rules.IntArray.seg out (0 : Int) (0 : Int) a)
  ** (naive_C_Rules.IntArray.undef_seg out (0 : Int) (3 * n))
) ∨
(
forall (n : Int) ,
forall (PreH1 : ((Z.land n 1) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  TT && emp 
|--
  “ (IdentityRange (0 : Int) (@List.nil Int)) ” &&
  “ ((Z.rem n 2) = 1) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  pre_process
  have hi := identity_range_nil
  have hbit : n%2≠0 := by rw [←land_one_mod];exact PreH1
  have hr : Z.rem n 2=1 := by
    unfold Z.rem
    rw [Int.tmod_eq_emod_of_nonneg (by omega)]
    omega
  entailer!

private noncomputable def canonical_solver_entail_wit_2 : Prop :=

  (
forall (n : Int) (out : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  (naive_C_Rules.IntArray.seg out (0 : Int) (i + 1) (a ++ (i :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out (i + 1) (3 * n))
|--
  EX a_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (IdentityRange (i + 1) a_2) ”
  &&  (naive_C_Rules.IntArray.seg out (0 : Int) (i + 1) a_2)
  ** (naive_C_Rules.IntArray.undef_seg out (i + 1) (3 * n))
) ∨
(
forall (n : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  TT && emp 
|--
  “ (IdentityRange (i + 1) (a ++ (i :: (@List.nil Int)))) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  pre_process
  have hs := identity_range_snoc i a PreH7
  entailer!

private noncomputable def canonical_solver_entail_wit_3 : Prop :=

  (
forall (n : Int) (out : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  (naive_C_Rules.IntArray.seg out (0 : Int) i a)
  ** (naive_C_Rules.IntArray.undef_seg out i (3 * n))
|--
  EX a_2 : (List Int), EX b : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (IdentityRange n a_2) ” &&
  “ (IdentityRange (0 : Int) b) ”
  &&  (naive_C_Rules.IntArray.seg out (0 : Int) n a_2)
  ** (naive_C_Rules.IntArray.seg out n (n + (0 : Int)) b)
  ** (naive_C_Rules.IntArray.undef_seg out (n + (0 : Int)) (3 * n))
) ∨
(
forall (n : Int) (out : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange i a)) ,
  (naive_C_Rules.IntArray.seg out (0 : Int) i a)
|--
  EX a_2 : (List Int), EX b : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (IdentityRange n a_2) ” &&
  “ (IdentityRange (0 : Int) b) ”
  &&  (naive_C_Rules.IntArray.seg out (0 : Int) n a_2)
  ** (naive_C_Rules.IntArray.seg out n (n + (0 : Int)) b)
)


theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  pre_process
  have hi : i=n := by omega
  subst i
  Exists a []
  simp only [Int.add_zero]
  rel_rw [naive_C_Rules.IntArray.seg_empty out n n]
  have hs := identity_range_nil
  entailer!

private noncomputable def canonical_solver_entail_wit_4 : Prop :=

  (
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  (naive_C_Rules.IntArray.seg out n ((n + i) + 1) (b ++ (i :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out ((n + i) + 1) (3 * n))
  ** (naive_C_Rules.IntArray.seg out (0 : Int) n a)
|--
  EX a_2 : (List Int), EX b_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (IdentityRange n a_2) ” &&
  “ (IdentityRange (i + 1) b_2) ”
  &&  (naive_C_Rules.IntArray.seg out (0 : Int) n a_2)
  ** (naive_C_Rules.IntArray.seg out n (n + (i + 1)) b_2)
  ** (naive_C_Rules.IntArray.undef_seg out (n + (i + 1)) (3 * n))
) ∨
(
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  (naive_C_Rules.IntArray.seg out n ((n + i) + 1) (b ++ (i :: (@List.nil Int))))
|--
  EX b_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (IdentityRange n a) ” &&
  “ (IdentityRange (i + 1) b_2) ”
  &&  (naive_C_Rules.IntArray.seg out n (n + (i + 1)) b_2)
)


theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  right
  pre_process
  Exists (b++[i])
  have hs := identity_range_snoc i b PreH8
  rw [Int.add_assoc]
  entailer!

private noncomputable def canonical_solver_entail_wit_5 : Prop :=

  (
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  (naive_C_Rules.IntArray.seg out (0 : Int) n a)
  ** (naive_C_Rules.IntArray.seg out n (n + i) b)
  ** (naive_C_Rules.IntArray.undef_seg out (n + i) (3 * n))
|--
  EX a_2 : (List Int), EX b_2 : (List Int), EX c : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (IdentityRange n a_2) ” &&
  “ (IdentityRange n b_2) ” &&
  “ (TwiceModRange n (0 : Int) c) ”
  &&  (naive_C_Rules.IntArray.seg out (0 : Int) n a_2)
  ** (naive_C_Rules.IntArray.seg out n (2 * n) b_2)
  ** (naive_C_Rules.IntArray.seg out (2 * n) ((2 * n) + (0 : Int)) c)
  ** (naive_C_Rules.IntArray.undef_seg out ((2 * n) + (0 : Int)) (3 * n))
) ∨
(
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange i b)) ,
  (naive_C_Rules.IntArray.seg out n (n + i) b)
|--
  EX b_2 : (List Int), EX c : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (IdentityRange n a) ” &&
  “ (IdentityRange n b_2) ” &&
  “ (TwiceModRange n (0 : Int) c) ”
  &&  (naive_C_Rules.IntArray.seg out n (2 * n) b_2)
  ** (naive_C_Rules.IntArray.seg out (2 * n) ((2 * n) + (0 : Int)) c)
)


theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  right
  pre_process
  have hi : i=n := by omega
  subst i
  Exists b []
  simp only [Int.add_zero]
  rw [show n+n=2*n by omega]
  rel_rw [naive_C_Rules.IntArray.seg_empty out (2*n) (2*n)]
  have hs := twice_mod_range_nil n
  entailer!

private noncomputable def canonical_solver_entail_wit_6 : Prop :=

  (
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  (naive_C_Rules.IntArray.seg out (2 * n) (((2 * n) + i) + 1) (c ++ ((Z.rem (2 * i) n) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out (((2 * n) + i) + 1) (3 * n))
  ** (naive_C_Rules.IntArray.seg out (0 : Int) n a)
  ** (naive_C_Rules.IntArray.seg out n (2 * n) b)
|--
  EX a_2 : (List Int), EX b_2 : (List Int), EX c_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (IdentityRange n a_2) ” &&
  “ (IdentityRange n b_2) ” &&
  “ (TwiceModRange n (i + 1) c_2) ”
  &&  (naive_C_Rules.IntArray.seg out (0 : Int) n a_2)
  ** (naive_C_Rules.IntArray.seg out n (2 * n) b_2)
  ** (naive_C_Rules.IntArray.seg out (2 * n) ((2 * n) + (i + 1)) c_2)
  ** (naive_C_Rules.IntArray.undef_seg out ((2 * n) + (i + 1)) (3 * n))
) ∨
(
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  (naive_C_Rules.IntArray.seg out (2 * n) (((2 * n) + i) + 1) (c ++ ((Z.rem (2 * i) n) :: (@List.nil Int))))
|--
  EX c_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.rem n 2) = 1) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (IdentityRange n a) ” &&
  “ (IdentityRange n b) ” &&
  “ (TwiceModRange n (i + 1) c_2) ”
  &&  (naive_C_Rules.IntArray.seg out (2 * n) ((2 * n) + (i + 1)) c_2)
)


theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  pre_process
  have hr : Z.rem (2*i) n=Z.modulo (2*i) n := by
    unfold Z.rem Z.modulo
    rw [Int.tmod_eq_emod_of_nonneg (by omega),Int.fmod_eq_emod_of_nonneg _ (by omega)]
  rw [hr,Int.add_assoc]
  Exists (c++[Z.modulo (2*i) n])
  have hs := twice_mod_range_snoc n i c (by omega) PreH9
  entailer!

private noncomputable def canonical_solver_return_wit_1 : Prop :=

  (
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  (naive_C_Rules.IntArray.seg out (0 : Int) n a)
  ** (naive_C_Rules.IntArray.seg out n (2 * n) b)
  ** (naive_C_Rules.IntArray.seg out (2 * n) ((2 * n) + i) c)
  ** (naive_C_Rules.IntArray.undef_seg out ((2 * n) + i) (3 * n))
|--
  EX a_2 : (List Int), EX b_2 : (List Int), EX c_2 : (List Int),
  “ (1 = 1) ” &&
  “ (Spec n ((@Option.some (((List Int) × (List Int)) × (List Int))) (((@Prod.mk ((List Int) × (List Int)) (List Int)) (((@Prod.mk (List Int) (List Int)) (a_2) (b_2))) (c_2))))) ”
  &&  (naive_C_Rules.IntArray.full out (3 * n) (a_2 ++ (b_2 ++ c_2)))
) ∨
(
forall (n : Int) (out : Int) (a : (List Int)) (b : (List Int)) (c : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : ((Z.rem n 2) = 1)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (IdentityRange n a)) (PreH8 : (IdentityRange n b)) (PreH9 : (TwiceModRange n i c)) ,
  (naive_C_Rules.IntArray.seg out (0 : Int) n a)
  ** (naive_C_Rules.IntArray.seg out n (2 * n) b)
  ** (naive_C_Rules.IntArray.seg out (2 * n) ((2 * n) + i) c)
|--
  EX a_2 : (List Int), EX b_2 : (List Int), EX c_2 : (List Int),
  “ (Spec n ((@Option.some (((List Int) × (List Int)) × (List Int))) (((@Prod.mk ((List Int) × (List Int)) (List Int)) (((@Prod.mk (List Int) (List Int)) (a_2) (b_2))) (c_2))))) ”
  &&  (naive_C_Rules.IntArray.full out (3 * n) (a_2 ++ (b_2 ++ c_2)))
)


theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  pre_process
  have hi : i=n := by omega
  subst i
  have hodd : n%2=1 := by
    have hr : Z.rem n 2=n%2 := Int.tmod_eq_emod_of_nonneg (by omega)
    rw [hr] at PreH4
    exact PreH4
  have hpa : a.Perm (SumLib.Zrange 0 n) := by
    rw [identity_range_eq n a (by omega) PreH7]
  have hpb : b.Perm (SumLib.Zrange 0 n) := by
    rw [identity_range_eq n b (by omega) PreH8]
  have hpc := twice_mod_permutation n c (by omega) hodd PreH9
  have hs : Spec n (some ((a,b),c)) := by
    refine Or.inl ⟨((a,b),c),rfl,hpa,hpb,hpc,?_⟩
    intro j hj
    change Z.modulo (Znth j a 0+Znth j b 0) n=Znth j c 0
    rw [PreH7.2 j hj,PreH8.2 j hj,PreH9.2 j hj,show j+j=2*j by omega]
  Exists a b c
  rw [show 2*n+n=3*n by omega]
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_seg out 0 n (2*n) a b (by omega))
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_full out 0 (2*n) (3*n) (a++b) c (by omega))
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero,List.append_assoc]
  entailer!

private noncomputable def canonical_solver_return_wit_2 : Prop :=

  (
forall (n : Int) (out : Int) ,
forall (PreH1 : ((Z.land n 1) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  (naive_C_Rules.IntArray.undef_full out (3 * n))
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (Spec n (@Option.none (((List Int) × (List Int)) × (List Int)))) ”
  &&  (naive_C_Rules.IntArray.undef_full out (3 * n))
) ∨
(
forall (n : Int) ,
forall (PreH1 : ((Z.land n 1) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) ,
  TT && emp 
|--
  “ (Spec n (@Option.none (((List Int) × (List Int)) × (List Int)))) ”
  &&  emp
)


theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  right
  pre_process
  have hs : Spec n none := by
    refine Or.inr ⟨rfl,?_⟩
    intro triple hl
    have ho := lucky_triple_odd n triple (by omega) hl
    rw [land_one_mod] at PreH1
    omega
  entailer!

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_proof_manual
