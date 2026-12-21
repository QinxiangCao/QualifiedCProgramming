import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

private theorem clear_factor_buffer (p n:Int) (xs:List Int) (hn:0≤n ∧ n≤40):
    naive_C_Rules.Int64Array.seg p 0 n xs ** naive_C_Rules.Int64Array.undef_seg p n 40
    |-- naive_C_Rules.Int64Array.undef_full p 40 := by
  have merge:naive_C_Rules.Int64Array.undef_seg p 0 n ** naive_C_Rules.Int64Array.undef_seg p n 40
      |-- naive_C_Rules.Int64Array.undef_full p 40 := by
    simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using
      (naive_C_Rules.Int64Array.undef_seg_merge_to_undef_full p 0 n 40 hn)
  exact naive_C_Rules.toContext.derivable1_trans _ _ _
    (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _
      (naive_C_Rules.Int64Array.seg_to_undef_seg p 0 n xs) (fun _ hh=>hh)) merge

private noncomputable def canonical_solver_safety_wit_10 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int64 |-> ((Z.quot n_2 d)))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ (((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1)) ”
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int64 |-> ((Z.quot n_2 d)))
  ** ((( &( "d" ) )) # Int64 |-> (d))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  “ (((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1)) ”
)

theorem proof_of_solver_safety_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_safety_wit_10 := by
  change canonical_solver_safety_wit_10
  unfold canonical_solver_safety_wit_10
  right
  intro n ps es e n_2 d m H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have heb:=H13.2.2.2.2.2.2.2.1
  have her:Znth m (es++[e]) 0=e:=by rw[←H11,Seq.read_last]
  intro state hh
  constructor
  all_goals change _ ≤ _
  all_goals try simp only[Int.sub_zero]
  all_goals rw[her]
  all_goals omega

private noncomputable def canonical_solver_safety_wit_32 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((prod_2 * (Znth (i - (0 : Int)) ps (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))) ”
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((prod_2 * (Znth (i - (0 : Int)) ps (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))) ”
)

theorem proof_of_solver_safety_wit_32 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_safety_wit_32 := by
  change canonical_solver_safety_wit_32
  unfold canonical_solver_safety_wit_32
  right
  intro n ps es n_2 m maxe k i total prod_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hp:=H20.2.2.2.2.2 i (by omega) H1
  have hb:=H20.2.2.2.2.1
  have hpr:=profile_prime_read ps es i H20.1.2.2.1 (by omega)
  rw[←hpr.2] at hp
  have hlo:0 ≤ prod_2*Znth i ps 0:=mul_nonneg (by omega) (by omega)
  intro state hh
  constructor
  all_goals change _ ≤ _
  all_goals try simp only[Int.sub_zero]
  all_goals omega

private noncomputable def canonical_solver_safety_wit_33 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((total + prod_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + prod_2)) ”
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  ((( &( "n" ) )) # Int64 |-> (n_2))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "maxe" ) )) # Int64 |-> (maxe))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prod" ) )) # Int64 |-> (prod_2))
  ** (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  “ ((total + prod_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + prod_2)) ”
)

theorem proof_of_solver_safety_wit_33 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_safety_wit_33 := by
  change canonical_solver_safety_wit_33
  unfold canonical_solver_safety_wit_33
  right
  intro n ps es n_2 m maxe k i total prod_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hp:=H19.2.2.2.2.1
  have ht:=H18.2.2.2.2.1
  intro state hh
  constructor
  all_goals change _ ≤ _
  all_goals try simp only[Int.sub_zero]
  all_goals omega

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) ,
  (naive_C_Rules.Int64Array.undef_full ( &( "ex" ) ) 40)
  ** (naive_C_Rules.Int64Array.undef_full ( &( "pr" ) ) 40)
|--
  EX ps : (List Int), EX es : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= n) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= n) ” &&
  “ ((2 * 2) <= 1000000000000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 29) ” &&
  “ (((@Zlength Int) (ps)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (es)) = (0 : Int)) ” &&
  “ (FactorScan n n 2 ps es) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) (0 : Int) ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) (0 : Int) 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (0 : Int) es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) (0 : Int) 40)
) ∨
(
forall (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) ,
  TT && emp 
|--
  “ (FactorScan n n 2 (@List.nil Int) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro n H1 H2
  try simp only[Int.sub_zero] at H1 H2
  have hp:=scan_initial n ⟨H1,H2⟩
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (FactorScan n n 2 (@List.nil Int) (@List.nil Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hp1,hp2,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int), EX e : Int,
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (ExtractionScale n_2 d e) ” &&
  “ (FactorExtract n n_2 d ps_2 es_2 e) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps_2 ++ (d :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es_2 ++ (e :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  TT && emp 
|--
  “ (FactorExtract n n_2 d ps es (0 : Int)) ” &&
  “ (ExtractionScale n_2 d (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro n ps es n_2 d m H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  obtain ⟨hscale,hp⟩:=extract_initial n n_2 d ps es H14 H1 H2
  exact fun _ hh => ⟨hp, hscale, hh.2⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (naive_C_Rules.Int64Array.full ( &( "ex" ) ) (m + 1) ((@replace_Znth Int) (m) (((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1)) ((es ++ (e :: (@List.nil Int))))))
  ** (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int), EX e_2 : Int,
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= (Z.quot n_2 d)) ” &&
  “ ((Z.quot n_2 d) <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (ExtractionScale (Z.quot n_2 d) d e_2) ” &&
  “ (FactorExtract n (Z.quot n_2 d) d ps_2 es_2 e_2) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps_2 ++ (d :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es_2 ++ (e_2 :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (naive_C_Rules.Int64Array.full ( &( "ex" ) ) (m + 1) ((@replace_Znth Int) (m) (((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1)) ((es ++ (e :: (@List.nil Int))))))
|--
  EX ps_2 : (List Int), EX es_2 : (List Int), EX e_2 : Int,
  “ ((ps ++ (d :: (@List.nil Int))) = (ps_2 ++ (d :: (@List.nil Int)))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= (Z.quot n_2 d)) ” &&
  “ ((Z.quot n_2 d) <= n) ” &&
  “ (2 <= d) ” &&
  “ (d <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (ExtractionScale (Z.quot n_2 d) d e_2) ” &&
  “ (FactorExtract n (Z.quot n_2 d) d ps_2 es_2 e_2) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es_2 ++ (e_2 :: (@List.nil Int))))
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  right
  intro n ps es e n_2 d m H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  obtain ⟨hscale,hp⟩:=extract_step n n_2 d ps es e H13 H12 H1
  have hq:=hp.2.1
  have hre:replace_Znth m (Znth m (es++[e]) 0+1) (es++[e])=es++[e+1]:=by rw[←H11,increment_last]
  have hsp :
    (naive_C_Rules.Int64Array.full ( &( "ex" ) ) (m + 1) ((@replace_Znth Int) (m) (((Znth (m - (0 : Int)) (es ++ (e :: (@List.nil Int))) (0 : Int)) + 1)) ((es ++ (e :: (@List.nil Int))))))
    |-- (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) ((es) ++ (((e+1)) :: (@List.nil Int)))) := by
    try simp only[Int.sub_zero]
    rw[hre]
    sep_apply (naive_C_Rules.Int64Array.full_to_seg (&("ex")) (m+1) (es++[e+1]))
    entailer!
  have hp0 : ((ps ++ (d :: (@List.nil Int))) = ((ps) ++ (d :: (@List.nil Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (n <= 1000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= (Z.quot n_2 d)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : ((Z.quot n_2 d) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (2 <= d) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (d <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : ((0 : Int) <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (m <= 29) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (((@Zlength Int) ((ps))) = m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (((@Zlength Int) ((es))) = m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (ExtractionScale (Z.quot n_2 d) d ((e+1))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp12 : (FactorExtract n (Z.quot n_2 d) d (ps) (es) ((e+1))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨ps,es,(e+1),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_4_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (d :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (e :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= (d + 1)) ” &&
  “ ((d + 1) <= n) ” &&
  “ (((d + 1) * (d + 1)) <= 1000000000000000000) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= 29) ” &&
  “ (((@Zlength Int) (ps_2)) = (m + 1)) ” &&
  “ (((@Zlength Int) (es_2)) = (m + 1)) ” &&
  “ (FactorScan n n_2 (d + 1) ps_2 es_2) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (e : Int) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (2 <= d)) (PreH7 : (d <= n)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 29)) (PreH10 : (((@Zlength Int) (ps)) = m)) (PreH11 : (((@Zlength Int) (es)) = m)) (PreH12 : (ExtractionScale n_2 d e)) (PreH13 : (FactorExtract n n_2 d ps es e)) ,
  TT && emp 
|--
  “ (FactorScan n n_2 (d + 1) (ps ++ (d :: (@List.nil Int))) (es ++ (e :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((es ++ (e :: (@List.nil Int))))) = (m + 1)) ” &&
  “ (((@Zlength Int) ((ps ++ (d :: (@List.nil Int))))) = (m + 1)) ” &&
  “ ((m + 1) <= 29) ” &&
  “ (((d + 1) * (d + 1)) <= 1000000000000000000) ” &&
  “ ((d + 1) <= n) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_4_1 := by
  change canonical_solver_entail_wit_4_1
  unfold canonical_solver_entail_wit_4_1
  right
  intro n ps es e n_2 d m H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have hp:=extract_finish n n_2 d ps es e H13 H12 H1
  have hcap:=hp.2.2.2.1
  rw[Seq.length_snoc] at hcap
  have hd:=hp.2.2.1
  have hsquare:(d+1)*(d+1) ≤ 1000000000000000000:=by nlinarith
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (FactorScan n n_2 (d + 1) (ps ++ (d :: (@List.nil Int))) (es ++ (e :: (@List.nil Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (((@Zlength Int) ((es ++ (e :: (@List.nil Int))))) = (m + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) ((ps ++ (d :: (@List.nil Int))))) = (m + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : ((m + 1) <= 29) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((d + 1) * (d + 1)) <= 1000000000000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : ((d + 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_4_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (2 <= (d + 1)) ” &&
  “ ((d + 1) <= n) ” &&
  “ (((d + 1) * (d + 1)) <= 1000000000000000000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 29) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (FactorScan n n_2 (d + 1) ps_2 es_2) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : ((Z.rem n_2 d) ≠ (0 : Int))) (PreH2 : ((d * d) <= n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  TT && emp 
|--
  “ (FactorScan n n_2 (d + 1) ps es) ” &&
  “ (((d + 1) * (d + 1)) <= 1000000000000000000) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_4_2 := by
  change canonical_solver_entail_wit_4_2
  unfold canonical_solver_entail_wit_4_2
  right
  intro n ps es n_2 d m H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hp:=scan_skip n n_2 d ps es H14 H1 H2
  have hd:=hp.2.2.1
  have hsquare:(d+1)*(d+1) ≤ 1000000000000000000:=by nlinarith
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (FactorScan n n_2 (d + 1) ps es) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (((d + 1) * (d + 1)) <= 1000000000000000000) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hp1,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) (es ++ (1 :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) (ps ++ (n_2 :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= (m + 1)) ” &&
  “ ((m + 1) <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = (m + 1)) ” &&
  “ (((@Zlength Int) (es_2)) = (m + 1)) ” &&
  “ (PrimeFactorization n ps_2 es_2) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) (m + 1) ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) (m + 1) 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) (m + 1) es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) (m + 1) 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 > 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  TT && emp 
|--
  “ (PrimeFactorization n (ps ++ (n_2 :: (@List.nil Int))) (es ++ (1 :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((es ++ (1 :: (@List.nil Int))))) = (m + 1)) ” &&
  “ (((@Zlength Int) ((ps ++ (n_2 :: (@List.nil Int))))) = (m + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  right
  intro n ps es n_2 d m H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hp:=scan_complete_prime n n_2 d ps es H14 H1 H2
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (PrimeFactorization n (ps ++ (n_2 :: (@List.nil Int))) (es ++ (1 :: (@List.nil Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (((@Zlength Int) ((es ++ (1 :: (@List.nil Int))))) = (m + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (((@Zlength Int) ((ps ++ (n_2 :: (@List.nil Int))))) = (m + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hp1,hp2,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 <= 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (PrimeFactorization n ps_2 es_2) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (d : Int) (m : Int) ,
forall (PreH1 : (n_2 <= 1)) (PreH2 : ((d * d) > n_2)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (2 <= d)) (PreH8 : (d <= n)) (PreH9 : ((d * d) <= 1000000000000000000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 29)) (PreH12 : (((@Zlength Int) (ps)) = m)) (PreH13 : (((@Zlength Int) (es)) = m)) (PreH14 : (FactorScan n n_2 d ps es)) ,
  TT && emp 
|--
  “ (PrimeFactorization n ps es) ” &&
  “ (1 <= m) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  right
  intro n ps es n_2 d m H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have he:n_2=1:=by omega
  have hp:=scan_complete_one n d ps es (by simpa only[he] using H14)
  have hlen:=factorization_length_positive n ps es hp
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (PrimeFactorization n ps es) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hp1,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Int) (ps)) = m)) (PreH8 : (((@Zlength Int) (es)) = m)) (PreH9 : (PrimeFactorization n ps es)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (PrefixMaximum es_2 (0 : Int) (0 : Int)) ” &&
  “ (PrimeFactorization n ps_2 es_2) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (((@Zlength Int) (ps)) = m)) (PreH8 : (((@Zlength Int) (es)) = m)) (PreH9 : (PrimeFactorization n ps es)) ,
  TT && emp 
|--
  “ (PrefixMaximum es (0 : Int) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_6 := by
  change canonical_solver_entail_wit_6
  unfold canonical_solver_entail_wit_6
  right
  intro n ps es n_2 m H1 H2 H3 H4 H5 H6 H7 H8 H9
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9
  have hp:=maximum_initial es
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (PrefixMaximum es (0 : Int) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_7_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (PrefixMaximum es_2 (i + 1) (Znth (i - (0 : Int)) es (0 : Int))) ” &&
  “ (PrimeFactorization n ps_2 es_2) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) > maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  TT && emp 
|--
  “ (PrefixMaximum es (i + 1) (Znth (i - (0 : Int)) es (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_7_1 := by
  change canonical_solver_entail_wit_7_1
  unfold canonical_solver_entail_wit_7_1
  right
  intro n ps es n_2 m i maxe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hp:=maximum_step ps es i maxe H14.2.2.1 (by omega) H13
  rw[max_eq_right (by omega)] at hp
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (PrefixMaximum es (i + 1) (Znth (i - (0 : Int)) es (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_7_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (PrefixMaximum es_2 (i + 1) maxe) ” &&
  “ (PrimeFactorization n ps_2 es_2) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) <= maxe)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : (PrefixMaximum es i maxe)) (PreH14 : (PrimeFactorization n ps es)) ,
  TT && emp 
|--
  “ (PrefixMaximum es (i + 1) maxe) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_7_2 := by
  change canonical_solver_entail_wit_7_2
  unfold canonical_solver_entail_wit_7_2
  right
  intro n ps es n_2 m i maxe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hp:=maximum_step ps es i maxe H14.2.2.1 (by omega) H13
  rw[max_eq_left (by omega)] at hp
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (PrefixMaximum es (i + 1) maxe) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (maxe + 1)) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe 1 (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (i : Int) (maxe : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : (PrefixMaximum es i maxe)) (PreH13 : (PrimeFactorization n ps es)) ,
  TT && emp 
|--
  “ (LayerSumPrefix n ps es maxe 1 (0 : Int)) ” &&
  “ (LayerOptimalityCertificate n ps es maxe) ” &&
  “ (MaximumExponent es maxe) ” &&
  “ (1 <= (maxe + 1)) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= maxe) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_8 := by
  change canonical_solver_entail_wit_8
  unfold canonical_solver_entail_wit_8
  right
  intro n ps es n_2 m i maxe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  have he:i=Zlength es:=by omega
  have hm:MaximumExponent es maxe:=by simpa only[he] using H12
  have hb:=maximum_positive n ps es maxe H13 hm
  have hp:=layer_sum_initial n ps es maxe H13 hm
  have hc:=layer_certificate n ps es maxe H13 hm
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (LayerSumPrefix n ps es maxe 1 (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (LayerOptimalityCertificate n ps es maxe) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (MaximumExponent es maxe) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (1 <= (maxe + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (maxe <= 30) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (1 <= maxe) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_9 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (total : Int) ,
forall (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1))) (PreH14 : (MaximumExponent es maxe)) (PreH15 : (LayerOptimalityCertificate n ps es maxe)) (PreH16 : (LayerSumPrefix n ps es maxe k total)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= k) ” &&
  “ (k <= maxe) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe k total) ” &&
  “ (LayerProductPrefix n ps_2 es_2 k (0 : Int) 1) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (total : Int) ,
forall (PreH1 : (k <= maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1))) (PreH14 : (MaximumExponent es maxe)) (PreH15 : (LayerOptimalityCertificate n ps es maxe)) (PreH16 : (LayerSumPrefix n ps es maxe k total)) ,
  TT && emp 
|--
  “ (LayerProductPrefix n ps es k (0 : Int) 1) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_9 := by
  change canonical_solver_entail_wit_9
  unfold canonical_solver_entail_wit_9
  right
  intro n ps es n_2 m maxe k total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have hp:=layer_product_initial n ps es k H16.1 (by omega)
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (LayerProductPrefix n ps es k (0 : Int) 1) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_10_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= k) ” &&
  “ (k <= maxe) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe k total) ” &&
  “ (LayerProductPrefix n ps_2 es_2 k (i + 1) (prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) >= k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  TT && emp 
|--
  “ (LayerProductPrefix n ps es k (i + 1) (prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_10_1 := by
  change canonical_solver_entail_wit_10_1
  unfold canonical_solver_entail_wit_10_1
  right
  intro n ps es n_2 m maxe k i total prod_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hp:=layer_product_step n ps es k i prod_2 H20 (by omega)
  have hr:=profile_prime_read ps es i H20.1.2.2.1 (by omega)
  rw[if_pos H1,←hr.2] at hp
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (LayerProductPrefix n ps es k (i + 1) (prod_2 * (Znth (i - (0 : Int)) ps (0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_10_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= k) ” &&
  “ (k <= maxe) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe k total) ” &&
  “ (LayerProductPrefix n ps_2 es_2 k (i + 1) prod_2) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) es (0 : Int)) < k)) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= n_2)) (PreH6 : (n_2 <= n)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (((@Zlength Int) (ps)) = m)) (PreH10 : (((@Zlength Int) (es)) = m)) (PreH11 : (1 <= maxe)) (PreH12 : (maxe <= 30)) (PreH13 : (1 <= k)) (PreH14 : (k <= maxe)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= m)) (PreH17 : (MaximumExponent es maxe)) (PreH18 : (LayerOptimalityCertificate n ps es maxe)) (PreH19 : (LayerSumPrefix n ps es maxe k total)) (PreH20 : (LayerProductPrefix n ps es k i prod_2)) ,
  TT && emp 
|--
  “ (LayerProductPrefix n ps es k (i + 1) prod_2) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_10_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_10_2 := by
  change canonical_solver_entail_wit_10_2
  unfold canonical_solver_entail_wit_10_2
  right
  intro n ps es n_2 m maxe k i total prod_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hp:=layer_product_step n ps es k i prod_2 H20 (by omega)
  rw[if_neg (by omega),mul_one] at hp
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (LayerProductPrefix n ps es k (i + 1) prod_2) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_11 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= (maxe + 1)) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe (k + 1) (total + prod_2)) ”
  &&  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es_2)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (i : Int) (total : Int) (prod_2 : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= maxe)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= m)) (PreH16 : (MaximumExponent es maxe)) (PreH17 : (LayerOptimalityCertificate n ps es maxe)) (PreH18 : (LayerSumPrefix n ps es maxe k total)) (PreH19 : (LayerProductPrefix n ps es k i prod_2)) ,
  TT && emp 
|--
  “ (LayerSumPrefix n ps es maxe (k + 1) (total + prod_2)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_11 := by
  change canonical_solver_entail_wit_11
  unfold canonical_solver_entail_wit_11
  right
  intro n ps es n_2 m maxe k i total prod_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  have hi:i=Zlength ps:=by omega
  have he:prod_2=LayerValue ps es k:=by simpa only[hi,LayerValue] using H19.2.2.2.1
  have hp:=layer_sum_step n ps es maxe k total H18 H13
  rw[←he] at hp
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : (LayerSumPrefix n ps es maxe (k + 1) (total + prod_2)) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hsp state hh⟩

private noncomputable def canonical_solver_entail_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (total : Int) ,
forall (PreH1 : (k > maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1))) (PreH14 : (MaximumExponent es maxe)) (PreH15 : (LayerOptimalityCertificate n ps es maxe)) (PreH16 : (LayerSumPrefix n ps es maxe k total)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe (maxe + 1) total) ” &&
  “ (FactorizationAnswer n ps_2 es_2 total) ”
  &&  (naive_C_Rules.Int64Array.undef_full ( &( "pr" ) ) 40)
  ** (naive_C_Rules.Int64Array.undef_full ( &( "ex" ) ) 40)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (k : Int) (total : Int) ,
forall (PreH1 : (k > maxe)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= n_2)) (PreH5 : (n_2 <= n)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (((@Zlength Int) (ps)) = m)) (PreH9 : (((@Zlength Int) (es)) = m)) (PreH10 : (1 <= maxe)) (PreH11 : (maxe <= 30)) (PreH12 : (1 <= k)) (PreH13 : (k <= (maxe + 1))) (PreH14 : (MaximumExponent es maxe)) (PreH15 : (LayerOptimalityCertificate n ps es maxe)) (PreH16 : (LayerSumPrefix n ps es maxe k total)) ,
  (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (1 <= n_2) ” &&
  “ (n_2 <= n) ” &&
  “ (1 <= m) ” &&
  “ (m <= 30) ” &&
  “ (((@Zlength Int) (ps_2)) = m) ” &&
  “ (((@Zlength Int) (es_2)) = m) ” &&
  “ (1 <= maxe) ” &&
  “ (maxe <= 30) ” &&
  “ (MaximumExponent es_2 maxe) ” &&
  “ (LayerOptimalityCertificate n ps_2 es_2 maxe) ” &&
  “ (LayerSumPrefix n ps_2 es_2 maxe (maxe + 1) total) ” &&
  “ (FactorizationAnswer n ps_2 es_2 total) ”
  &&  (naive_C_Rules.Int64Array.undef_full ( &( "pr" ) ) 40)
  ** (naive_C_Rules.Int64Array.undef_full ( &( "ex" ) ) 40)
)

theorem proof_of_solver_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_entail_wit_12 := by
  change canonical_solver_entail_wit_12
  unfold canonical_solver_entail_wit_12
  right
  intro n ps es n_2 m maxe k total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  have he:k=maxe+1:=by omega
  have hp:LayerSumPrefix n ps es maxe (maxe+1) total:=by simpa only[he] using H16
  have ha:=layer_sum_complete n ps es maxe total hp
  have hsp :
    (naive_C_Rules.Int64Array.seg ( &( "pr" ) ) (0 : Int) m ps)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "pr" ) ) m 40)
  ** (naive_C_Rules.Int64Array.seg ( &( "ex" ) ) (0 : Int) m es)
  ** (naive_C_Rules.Int64Array.undef_seg ( &( "ex" ) ) m 40)
    |-- (naive_C_Rules.Int64Array.undef_full ( &( "pr" ) ) 40)
  ** (naive_C_Rules.Int64Array.undef_full ( &( "ex" ) ) 40) := by
    try simp only[Int.sub_zero]
    refine naive_C_Rules.toContext.derivable1_trans _
      ((naive_C_Rules.Int64Array.seg (&("pr")) 0 m ps ** naive_C_Rules.Int64Array.undef_seg (&("pr")) m 40) **
       (naive_C_Rules.Int64Array.seg (&("ex")) 0 m es ** naive_C_Rules.Int64Array.undef_seg (&("ex")) m 40)) _ ?_ ?_
    · cancel
    · exact naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _
        (clear_factor_buffer (&("pr")) m ps (by omega))
        (clear_factor_buffer (&("ex")) m es (by omega))
  have hp0 : (1 <= n_2) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp1 : (n_2 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp2 : (1 <= m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp3 : (m <= 30) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp4 : (((@Zlength Int) ((ps))) = m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp5 : (((@Zlength Int) ((es))) = m) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp6 : (1 <= maxe) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp7 : (maxe <= 30) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp8 : (MaximumExponent (es) maxe) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp9 : (LayerOptimalityCertificate n (ps) (es) maxe) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp10 : (LayerSumPrefix n (ps) (es) maxe (maxe + 1) total) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  have hp11 : (FactorizationAnswer n (ps) (es) total) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨ps,es,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hsp state hh⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (total : Int) ,
forall (PreH1 : (1 <= n_2)) (PreH2 : (n_2 <= n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)) (PreH5 : (((@Zlength Int) (ps)) = m)) (PreH6 : (((@Zlength Int) (es)) = m)) (PreH7 : (1 <= maxe)) (PreH8 : (maxe <= 30)) (PreH9 : (MaximumExponent es maxe)) (PreH10 : (LayerOptimalityCertificate n ps es maxe)) (PreH11 : (LayerSumPrefix n ps es maxe (maxe + 1) total)) (PreH12 : (FactorizationAnswer n ps es total)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib.Spec  n total) ”
  &&  emp
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (n_2 : Int) (m : Int) (maxe : Int) (total : Int) ,
forall (PreH1 : (1 <= n_2)) (PreH2 : (n_2 <= n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)) (PreH5 : (((@Zlength Int) (ps)) = m)) (PreH6 : (((@Zlength Int) (es)) = m)) (PreH7 : (1 <= maxe)) (PreH8 : (maxe <= 30)) (PreH9 : (MaximumExponent es maxe)) (PreH10 : (LayerOptimalityCertificate n ps es maxe)) (PreH11 : (LayerSumPrefix n ps es maxe (maxe + 1) total)) (PreH12 : (FactorizationAnswer n ps es total)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib.Spec  n total) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro n ps es n_2 m maxe total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  try simp only[Int.sub_zero] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  have hp:=answer_spec n ps es maxe total H10 H11
  have hsp :
    TT && emp
    |-- emp := by
    try simp only[Int.sub_zero]
    exact fun _ hh=>hh.2
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib.Spec  n total) := by
    first | assumption | rfl | omega | (solve | simp only[Int.sub_zero,Seq.length_snoc,Int.sub_add_cancel,Int.add_sub_cancel,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN];first | assumption | omega)
  intro state hh
  exact ⟨hp0,hsp state hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_proof_manual
