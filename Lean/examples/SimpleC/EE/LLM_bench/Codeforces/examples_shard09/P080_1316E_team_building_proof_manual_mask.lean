import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_value_bounds
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_storage
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_correct
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_safety
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_heap_frame
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_role_init
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_role_step
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_auto

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_manual


open AUXLib SumLib CF09P080 SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance mask_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance mask_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance mask_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

private theorem quot_nonnegative (a b : Int) (ha : 0 ≤ a) : Z.quot a b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha

private theorem flat_index_bounds {person p j n:Int} (hp:0≤p) (hr:0≤person ∧ person<n) (hj:0≤j ∧ j<p) :
    0≤person*p+j ∧ person*p+j<n*p := by
  constructor <;> nlinarith [mul_nonneg hr.1 hp, mul_nonneg (show 0≤n-person-1 by omega) hp]

theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_1
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((0 : Int) <= (Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) ” &&
  “ ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) < full_3) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (person_2 <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (person_2 >= INT_MIN) ” &&
  “ ((0 : Int) <= ((person_2 * p) + j)) ” &&
  “ (((person_2 * p) + j) < (n * p)) ” &&
  “ (aud_2 <= INT_MAX) ” &&
  “ (used <= INT_MAX) ” &&
  “ (rank_2 <= INT_MAX) ” &&
  “ (m_2 <= INT_MAX) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (full_3 <= INT_MAX) ” &&
  “ (aud_2 >= INT_MIN) ” &&
  “ (used >= INT_MIN) ” &&
  “ (rank_2 >= INT_MIN) ” &&
  “ (m_2 >= INT_MIN) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (full_3 >= INT_MIN) ” &&
  “ ((Z.land m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) = (0 : Int)) ” &&
  “ (j < p) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= m_2) ” &&
  “ (m_2 < full_3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_3 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_3 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_3)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_3)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_3)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_3)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_3 order_sorted_3) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_3 (0 : Int))) ∧ ((Znth q audience_sorted_3 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_3 (0 : Int))) ∧ ((Znth q order_sorted_3 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_3 (0 : Int))) ∧ ((Znth q dp_values_3 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_3 (0 : Int)))) ∧ ((Znth q ndp_values_3 (0 : Int)) <= 100000000000000))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (2 <= (Z.shiftl 1 p)) ” &&
  “ ((Z.shiftl 1 p) <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < (Z.shiftl 1 p)) ” &&
  “ ((0 : Int) <= ((n - 1) - i)) ” &&
  “ (((n - 1) - i) < n) ” &&
  “ (person = (Znth ((n - 1) - i) order_sorted_2 (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values_2 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_2 p k i dp_values_2) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_2 order_sorted_2 skill p k i dp_values_2 ndp_values_2 m (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (Z.shiftl 1 p))) -> (((((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_2 (0 : Int)))) ∧ ((Znth q ndp_values_2 (0 : Int)) <= 100000000000000))) ” &&
  “ (((Znth m dp_values (0 : Int)) + (Znth rank audience_sorted (0 : Int))) > (Znth m ((@replace_Znth Int) (m) ((Znth m dp_values (0 : Int))) (ndp_values)) (0 : Int))) ” &&
  “ ((i - retval) < k) ” &&
  “ ((Znth m dp_values (0 : Int)) > (Znth m ndp_values (0 : Int))) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values (0 : Int)) ≠ (-(Z.shiftl 1 60))) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < 128) ” &&
  “ (person <= INT_MAX) ” &&
  “ (rank <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (full_2 <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (p <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (person >= INT_MIN) ” &&
  “ (rank >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (full_2 >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (p >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (m < full_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted)) = n) ” &&
  “ (((@Zlength Int) (order_sorted)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= full_2) ” &&
  “ (rank = ((n - 1) - i)) ” &&
  “ ((0 : Int) <= rank) ” &&
  “ (rank < n) ” &&
  “ (person = (Znth rank order_sorted (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (((@Zlength Int) (dp_values)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted order_sorted) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted p k i dp_values) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted order_sorted skill p k i dp_values ndp_values m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted (0 : Int))) ∧ ((Znth q audience_sorted (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted (0 : Int))) ∧ ((Znth q order_sorted (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((((-1152921504606846976) <= (Znth q dp_values (0 : Int))) ∧ ((Znth q dp_values (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values (0 : Int)))) ∧ ((Znth q ndp_values (0 : Int)) <= 100000000000000))) ”
  &&  ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
  have hb:=power_bounds (p:=j) (by omega)
  have hs:Z.shiftl 1 j=Z.pow 2 j:=shift_one_pow j (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by rw [hs,signed_small _ ⟨by omega,hb.2⟩]
  have hf:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hm:=mask_set_bounds (mask:=m_2) (p:=p) (role:=j) (by omega) (by omega)
  have hland:=Z_land_range_lo_r m_2 (Z.pow 2 j) (by omega)
  have hpairs:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hcur:=hpairs m_2 (by omega)
  have hnext:=hpairs (Z.lor m_2 (Z.pow 2 j)) (by omega)
  have hzero:Z.land m_2 (Z.pow 2 j)=0:=by rw [←he]; assumption
  have hskills:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskills (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  rw [he]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_2
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((0 : Int) <= (Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) ” &&
  “ ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) < full_3) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (person_2 <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (person_2 >= INT_MIN) ” &&
  “ ((0 : Int) <= ((person_2 * p) + j)) ” &&
  “ (((person_2 * p) + j) < (n * p)) ” &&
  “ (aud_2 <= INT_MAX) ” &&
  “ (used <= INT_MAX) ” &&
  “ (rank_2 <= INT_MAX) ” &&
  “ (m_2 <= INT_MAX) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (full_3 <= INT_MAX) ” &&
  “ (aud_2 >= INT_MIN) ” &&
  “ (used >= INT_MIN) ” &&
  “ (rank_2 >= INT_MIN) ” &&
  “ (m_2 >= INT_MIN) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (full_3 >= INT_MIN) ” &&
  “ ((Z.land m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) = (0 : Int)) ” &&
  “ (j < p) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= m_2) ” &&
  “ (m_2 < full_3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_3 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_3 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_3)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_3)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_3)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_3)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_3 order_sorted_3) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_3 (0 : Int))) ∧ ((Znth q audience_sorted_3 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_3 (0 : Int))) ∧ ((Znth q order_sorted_3 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_3 (0 : Int))) ∧ ((Znth q dp_values_3 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_3 (0 : Int)))) ∧ ((Znth q ndp_values_3 (0 : Int)) <= 100000000000000))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (2 <= (Z.shiftl 1 p)) ” &&
  “ ((Z.shiftl 1 p) <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < (Z.shiftl 1 p)) ” &&
  “ ((0 : Int) <= ((n - 1) - i)) ” &&
  “ (((n - 1) - i) < n) ” &&
  “ (person = (Znth ((n - 1) - i) order_sorted_2 (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values_2 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_2 p k i dp_values_2) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_2 order_sorted_2 skill p k i dp_values_2 ndp_values_2 m (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (Z.shiftl 1 p))) -> (((((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_2 (0 : Int)))) ∧ ((Znth q ndp_values_2 (0 : Int)) <= 100000000000000))) ” &&
  “ (((Znth m dp_values (0 : Int)) + (Znth rank audience_sorted (0 : Int))) > (Znth m ndp_values (0 : Int))) ” &&
  “ ((i - retval) < k) ” &&
  “ ((Znth m dp_values (0 : Int)) <= (Znth m ndp_values (0 : Int))) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values (0 : Int)) ≠ (-(Z.shiftl 1 60))) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < 128) ” &&
  “ (person <= INT_MAX) ” &&
  “ (rank <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (full_2 <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (p <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (person >= INT_MIN) ” &&
  “ (rank >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (full_2 >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (p >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (m < full_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted)) = n) ” &&
  “ (((@Zlength Int) (order_sorted)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= full_2) ” &&
  “ (rank = ((n - 1) - i)) ” &&
  “ ((0 : Int) <= rank) ” &&
  “ (rank < n) ” &&
  “ (person = (Znth rank order_sorted (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (((@Zlength Int) (dp_values)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted order_sorted) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted p k i dp_values) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted order_sorted skill p k i dp_values ndp_values m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted (0 : Int))) ∧ ((Znth q audience_sorted (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted (0 : Int))) ∧ ((Znth q order_sorted (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((((-1152921504606846976) <= (Znth q dp_values (0 : Int))) ∧ ((Znth q dp_values (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values (0 : Int)))) ∧ ((Znth q ndp_values (0 : Int)) <= 100000000000000))) ”
  &&  ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
  have hb:=power_bounds (p:=j) (by omega)
  have hs:Z.shiftl 1 j=Z.pow 2 j:=shift_one_pow j (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by rw [hs,signed_small _ ⟨by omega,hb.2⟩]
  have hf:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hm:=mask_set_bounds (mask:=m_2) (p:=p) (role:=j) (by omega) (by omega)
  have hland:=Z_land_range_lo_r m_2 (Z.pow 2 j) (by omega)
  have hpairs:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hcur:=hpairs m_2 (by omega)
  have hnext:=hpairs (Z.lor m_2 (Z.pow 2 j)) (by omega)
  have hzero:Z.land m_2 (Z.pow 2 j)=0:=by rw [←he]; assumption
  have hskills:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskills (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  rw [he]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_14_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_3
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((0 : Int) <= (Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) ” &&
  “ ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) < full_3) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (person_2 <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (person_2 >= INT_MIN) ” &&
  “ ((0 : Int) <= ((person_2 * p) + j)) ” &&
  “ (((person_2 * p) + j) < (n * p)) ” &&
  “ (aud_2 <= INT_MAX) ” &&
  “ (used <= INT_MAX) ” &&
  “ (rank_2 <= INT_MAX) ” &&
  “ (m_2 <= INT_MAX) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (full_3 <= INT_MAX) ” &&
  “ (aud_2 >= INT_MIN) ” &&
  “ (used >= INT_MIN) ” &&
  “ (rank_2 >= INT_MIN) ” &&
  “ (m_2 >= INT_MIN) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (full_3 >= INT_MIN) ” &&
  “ ((Z.land m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) = (0 : Int)) ” &&
  “ (j < p) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= m_2) ” &&
  “ (m_2 < full_3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_3 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_3 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_3)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_3)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_3)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_3)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_3 order_sorted_3) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_3 (0 : Int))) ∧ ((Znth q audience_sorted_3 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_3 (0 : Int))) ∧ ((Znth q order_sorted_3 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_3 (0 : Int))) ∧ ((Znth q dp_values_3 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_3 (0 : Int)))) ∧ ((Znth q ndp_values_3 (0 : Int)) <= 100000000000000))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (2 <= (Z.shiftl 1 p)) ” &&
  “ ((Z.shiftl 1 p) <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < (Z.shiftl 1 p)) ” &&
  “ ((0 : Int) <= ((n - 1) - i)) ” &&
  “ (((n - 1) - i) < n) ” &&
  “ (person = (Znth ((n - 1) - i) order_sorted_2 (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values_2 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_2 p k i dp_values_2) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_2 order_sorted_2 skill p k i dp_values_2 ndp_values_2 m (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (Z.shiftl 1 p))) -> (((((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_2 (0 : Int)))) ∧ ((Znth q ndp_values_2 (0 : Int)) <= 100000000000000))) ” &&
  “ (((Znth m dp_values (0 : Int)) + (Znth rank audience_sorted (0 : Int))) <= (Znth m ((@replace_Znth Int) (m) ((Znth m dp_values (0 : Int))) (ndp_values)) (0 : Int))) ” &&
  “ ((i - retval) < k) ” &&
  “ ((Znth m dp_values (0 : Int)) > (Znth m ndp_values (0 : Int))) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values (0 : Int)) ≠ (-(Z.shiftl 1 60))) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < 128) ” &&
  “ (person <= INT_MAX) ” &&
  “ (rank <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (full_2 <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (p <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (person >= INT_MIN) ” &&
  “ (rank >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (full_2 >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (p >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (m < full_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted)) = n) ” &&
  “ (((@Zlength Int) (order_sorted)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= full_2) ” &&
  “ (rank = ((n - 1) - i)) ” &&
  “ ((0 : Int) <= rank) ” &&
  “ (rank < n) ” &&
  “ (person = (Znth rank order_sorted (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (((@Zlength Int) (dp_values)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted order_sorted) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted p k i dp_values) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted order_sorted skill p k i dp_values ndp_values m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted (0 : Int))) ∧ ((Znth q audience_sorted (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted (0 : Int))) ∧ ((Znth q order_sorted (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((((-1152921504606846976) <= (Znth q dp_values (0 : Int))) ∧ ((Znth q dp_values (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values (0 : Int)))) ∧ ((Znth q ndp_values (0 : Int)) <= 100000000000000))) ”
  &&  ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
  have hb:=power_bounds (p:=j) (by omega)
  have hs:Z.shiftl 1 j=Z.pow 2 j:=shift_one_pow j (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by rw [hs,signed_small _ ⟨by omega,hb.2⟩]
  have hf:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hm:=mask_set_bounds (mask:=m_2) (p:=p) (role:=j) (by omega) (by omega)
  have hland:=Z_land_range_lo_r m_2 (Z.pow 2 j) (by omega)
  have hpairs:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hcur:=hpairs m_2 (by omega)
  have hnext:=hpairs (Z.lor m_2 (Z.pow 2 j)) (by omega)
  have hzero:Z.land m_2 (Z.pow 2 j)=0:=by rw [←he]; assumption
  have hskills:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskills (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  rw [he]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_14_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_4
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((0 : Int) <= (Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) ” &&
  “ ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) < full_3) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (person_2 <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (person_2 >= INT_MIN) ” &&
  “ ((0 : Int) <= ((person_2 * p) + j)) ” &&
  “ (((person_2 * p) + j) < (n * p)) ” &&
  “ (aud_2 <= INT_MAX) ” &&
  “ (used <= INT_MAX) ” &&
  “ (rank_2 <= INT_MAX) ” &&
  “ (m_2 <= INT_MAX) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (full_3 <= INT_MAX) ” &&
  “ (aud_2 >= INT_MIN) ” &&
  “ (used >= INT_MIN) ” &&
  “ (rank_2 >= INT_MIN) ” &&
  “ (m_2 >= INT_MIN) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (full_3 >= INT_MIN) ” &&
  “ ((Z.land m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) = (0 : Int)) ” &&
  “ (j < p) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= m_2) ” &&
  “ (m_2 < full_3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_3 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_3 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_3)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_3)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_3)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_3)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_3 order_sorted_3) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_3 (0 : Int))) ∧ ((Znth q audience_sorted_3 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_3 (0 : Int))) ∧ ((Znth q order_sorted_3 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_3 (0 : Int))) ∧ ((Znth q dp_values_3 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_3 (0 : Int)))) ∧ ((Znth q ndp_values_3 (0 : Int)) <= 100000000000000))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (2 <= (Z.shiftl 1 p)) ” &&
  “ ((Z.shiftl 1 p) <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < (Z.shiftl 1 p)) ” &&
  “ ((0 : Int) <= ((n - 1) - i)) ” &&
  “ (((n - 1) - i) < n) ” &&
  “ (person = (Znth ((n - 1) - i) order_sorted_2 (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values_2 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_2 p k i dp_values_2) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_2 order_sorted_2 skill p k i dp_values_2 ndp_values_2 m (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (Z.shiftl 1 p))) -> (((((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_2 (0 : Int)))) ∧ ((Znth q ndp_values_2 (0 : Int)) <= 100000000000000))) ” &&
  “ (((Znth m dp_values (0 : Int)) + (Znth rank audience_sorted (0 : Int))) <= (Znth m ndp_values (0 : Int))) ” &&
  “ ((i - retval) < k) ” &&
  “ ((Znth m dp_values (0 : Int)) <= (Znth m ndp_values (0 : Int))) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values (0 : Int)) ≠ (-(Z.shiftl 1 60))) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < 128) ” &&
  “ (person <= INT_MAX) ” &&
  “ (rank <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (full_2 <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (p <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (person >= INT_MIN) ” &&
  “ (rank >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (full_2 >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (p >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (m < full_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted)) = n) ” &&
  “ (((@Zlength Int) (order_sorted)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= full_2) ” &&
  “ (rank = ((n - 1) - i)) ” &&
  “ ((0 : Int) <= rank) ” &&
  “ (rank < n) ” &&
  “ (person = (Znth rank order_sorted (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (((@Zlength Int) (dp_values)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted order_sorted) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted p k i dp_values) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted order_sorted skill p k i dp_values ndp_values m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted (0 : Int))) ∧ ((Znth q audience_sorted (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted (0 : Int))) ∧ ((Znth q order_sorted (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((((-1152921504606846976) <= (Znth q dp_values (0 : Int))) ∧ ((Znth q dp_values (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values (0 : Int)))) ∧ ((Znth q ndp_values (0 : Int)) <= 100000000000000))) ”
  &&  ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
  have hb:=power_bounds (p:=j) (by omega)
  have hs:Z.shiftl 1 j=Z.pow 2 j:=shift_one_pow j (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by rw [hs,signed_small _ ⟨by omega,hb.2⟩]
  have hf:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hm:=mask_set_bounds (mask:=m_2) (p:=p) (role:=j) (by omega) (by omega)
  have hland:=Z_land_range_lo_r m_2 (Z.pow 2 j) (by omega)
  have hpairs:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hcur:=hpairs m_2 (by omega)
  have hnext:=hpairs (Z.lor m_2 (Z.pow 2 j)) (by omega)
  have hzero:Z.land m_2 (Z.pow 2 j)=0:=by rw [←he]; assumption
  have hskills:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskills (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  rw [he]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_14_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_5
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((0 : Int) <= (Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) ” &&
  “ ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) < full_3) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (person_2 <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (person_2 >= INT_MIN) ” &&
  “ ((0 : Int) <= ((person_2 * p) + j)) ” &&
  “ (((person_2 * p) + j) < (n * p)) ” &&
  “ (aud_2 <= INT_MAX) ” &&
  “ (used <= INT_MAX) ” &&
  “ (rank_2 <= INT_MAX) ” &&
  “ (m_2 <= INT_MAX) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (full_3 <= INT_MAX) ” &&
  “ (aud_2 >= INT_MIN) ” &&
  “ (used >= INT_MIN) ” &&
  “ (rank_2 >= INT_MIN) ” &&
  “ (m_2 >= INT_MIN) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (full_3 >= INT_MIN) ” &&
  “ ((Z.land m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) = (0 : Int)) ” &&
  “ (j < p) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= m_2) ” &&
  “ (m_2 < full_3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_3 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_3 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_3)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_3)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_3)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_3)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_3 order_sorted_3) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_3 (0 : Int))) ∧ ((Znth q audience_sorted_3 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_3 (0 : Int))) ∧ ((Znth q order_sorted_3 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_3 (0 : Int))) ∧ ((Znth q dp_values_3 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_3 (0 : Int)))) ∧ ((Znth q ndp_values_3 (0 : Int)) <= 100000000000000))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (2 <= (Z.shiftl 1 p)) ” &&
  “ ((Z.shiftl 1 p) <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < (Z.shiftl 1 p)) ” &&
  “ ((0 : Int) <= ((n - 1) - i)) ” &&
  “ (((n - 1) - i) < n) ” &&
  “ (person = (Znth ((n - 1) - i) order_sorted_2 (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values_2 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_2 p k i dp_values_2) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_2 order_sorted_2 skill p k i dp_values_2 ndp_values_2 m (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (Z.shiftl 1 p))) -> (((((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_2 (0 : Int)))) ∧ ((Znth q ndp_values_2 (0 : Int)) <= 100000000000000))) ” &&
  “ ((i - retval) >= k) ” &&
  “ ((Znth m dp_values (0 : Int)) > (Znth m ndp_values (0 : Int))) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values (0 : Int)) ≠ (-(Z.shiftl 1 60))) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < 128) ” &&
  “ (person <= INT_MAX) ” &&
  “ (rank <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (full_2 <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (p <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (person >= INT_MIN) ” &&
  “ (rank >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (full_2 >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (p >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (m < full_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted)) = n) ” &&
  “ (((@Zlength Int) (order_sorted)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= full_2) ” &&
  “ (rank = ((n - 1) - i)) ” &&
  “ ((0 : Int) <= rank) ” &&
  “ (rank < n) ” &&
  “ (person = (Znth rank order_sorted (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (((@Zlength Int) (dp_values)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted order_sorted) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted p k i dp_values) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted order_sorted skill p k i dp_values ndp_values m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted (0 : Int))) ∧ ((Znth q audience_sorted (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted (0 : Int))) ∧ ((Znth q order_sorted (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((((-1152921504606846976) <= (Znth q dp_values (0 : Int))) ∧ ((Znth q dp_values (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values (0 : Int)))) ∧ ((Znth q ndp_values (0 : Int)) <= 100000000000000))) ”
  &&  ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
  have hb:=power_bounds (p:=j) (by omega)
  have hs:Z.shiftl 1 j=Z.pow 2 j:=shift_one_pow j (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by rw [hs,signed_small _ ⟨by omega,hb.2⟩]
  have hf:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hm:=mask_set_bounds (mask:=m_2) (p:=p) (role:=j) (by omega) (by omega)
  have hland:=Z_land_range_lo_r m_2 (Z.pow 2 j) (by omega)
  have hpairs:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hcur:=hpairs m_2 (by omega)
  have hnext:=hpairs (Z.lor m_2 (Z.pow 2 j)) (by omega)
  have hzero:Z.land m_2 (Z.pow 2 j)=0:=by rw [←he]; assumption
  have hskills:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskills (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  rw [he]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_14_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_14_6
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((0 : Int) <= (Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) ” &&
  “ ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) < full_3) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int))) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (person_2 <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (person_2 >= INT_MIN) ” &&
  “ ((0 : Int) <= ((person_2 * p) + j)) ” &&
  “ (((person_2 * p) + j) < (n * p)) ” &&
  “ (aud_2 <= INT_MAX) ” &&
  “ (used <= INT_MAX) ” &&
  “ (rank_2 <= INT_MAX) ” &&
  “ (m_2 <= INT_MAX) ” &&
  “ (i_2 <= INT_MAX) ” &&
  “ (full_3 <= INT_MAX) ” &&
  “ (aud_2 >= INT_MIN) ” &&
  “ (used >= INT_MIN) ” &&
  “ (rank_2 >= INT_MIN) ” &&
  “ (m_2 >= INT_MIN) ” &&
  “ (i_2 >= INT_MIN) ” &&
  “ (full_3 >= INT_MIN) ” &&
  “ ((Z.land m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32))) = (0 : Int)) ” &&
  “ (j < p) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= m_2) ” &&
  “ (m_2 < full_3) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_3 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_3 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_3)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_3)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_3)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_3)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_3 order_sorted_3) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_3 (0 : Int))) ∧ ((Znth q audience_sorted_3 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_3 (0 : Int))) ∧ ((Znth q order_sorted_3 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_3 (0 : Int))) ∧ ((Znth q dp_values_3 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_3 (0 : Int)))) ∧ ((Znth q ndp_values_3 (0 : Int)) <= 100000000000000))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (2 <= (Z.shiftl 1 p)) ” &&
  “ ((Z.shiftl 1 p) <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < (Z.shiftl 1 p)) ” &&
  “ ((0 : Int) <= ((n - 1) - i)) ” &&
  “ (((n - 1) - i) < n) ” &&
  “ (person = (Znth ((n - 1) - i) order_sorted_2 (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values_2 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_2 p k i dp_values_2) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_2 order_sorted_2 skill p k i dp_values_2 ndp_values_2 m (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (Z.shiftl 1 p))) -> (((((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_2 (0 : Int)))) ∧ ((Znth q ndp_values_2 (0 : Int)) <= 100000000000000))) ” &&
  “ ((i - retval) >= k) ” &&
  “ ((Znth m dp_values (0 : Int)) <= (Znth m ndp_values (0 : Int))) ” &&
  “ (BitCount m retval) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 7) ” &&
  “ ((Znth m dp_values (0 : Int)) ≠ (-(Z.shiftl 1 60))) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m < 128) ” &&
  “ (person <= INT_MAX) ” &&
  “ (rank <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (full_2 <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (p <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (person >= INT_MIN) ” &&
  “ (rank >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (full_2 >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (p >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (m < full_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted)) = n) ” &&
  “ (((@Zlength Int) (order_sorted)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= full_2) ” &&
  “ (rank = ((n - 1) - i)) ” &&
  “ ((0 : Int) <= rank) ” &&
  “ (rank < n) ” &&
  “ (person = (Znth rank order_sorted (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (((@Zlength Int) (dp_values)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted order_sorted) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted p k i dp_values) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted order_sorted skill p k i dp_values ndp_values m) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted (0 : Int))) ∧ ((Znth q audience_sorted (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted (0 : Int))) ∧ ((Znth q order_sorted (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((((-1152921504606846976) <= (Znth q dp_values (0 : Int))) ∧ ((Znth q dp_values (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values (0 : Int)))) ∧ ((Znth q ndp_values (0 : Int)) <= 100000000000000))) ”
  &&  ((( &( "nm" ) )) # Int |-> ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** ((( &( "v" ) )) # Int64 |-> (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
  have hb:=power_bounds (p:=j) (by omega)
  have hs:Z.shiftl 1 j=Z.pow 2 j:=shift_one_pow j (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by rw [hs,signed_small _ ⟨by omega,hb.2⟩]
  have hf:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hm:=mask_set_bounds (mask:=m_2) (p:=p) (role:=j) (by omega) (by omega)
  have hland:=Z_land_range_lo_r m_2 (Z.pow 2 j) (by omega)
  have hpairs:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hcur:=hpairs m_2 (by omega)
  have hnext:=hpairs (Z.lor m_2 (Z.pow 2 j)) (by omega)
  have hzero:Z.land m_2 (Z.pow 2 j)=0:=by rw [←he]; assumption
  have hskills:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskills (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  rw [he]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_15_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_1
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  EX aud_input_2 : (List Int), EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input_2 = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input_2))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= (m_2 + 1)) ” &&
  “ ((m_2 + 1) <= full_3) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input_2 skill) ” &&
  “ (SortedPeopleState aud_input_2 order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input_2 skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 (m_2 + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hj:j=p:=by omega
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  rw [hj] at hp0
  have hp:=source_close (by omega : 0≤m_2) hp0
  Exists aud_input audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_15_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_2
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  EX aud_input_2 : (List Int), EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input_2 = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input_2))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= (m_2 + 1)) ” &&
  “ ((m_2 + 1) <= full_3) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input_2 skill) ” &&
  “ (SortedPeopleState aud_input_2 order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input_2 skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 (m_2 + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hj:j=p:=by omega
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  rw [hj] at hp0
  have hp:=source_close (by omega : 0≤m_2) hp0
  Exists aud_input audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_15_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_3
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  EX aud_input_2 : (List Int), EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input_2 = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input_2))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= (m_2 + 1)) ” &&
  “ ((m_2 + 1) <= full_3) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input_2 skill) ” &&
  “ (SortedPeopleState aud_input_2 order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input_2 skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 (m_2 + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hj:j=p:=by omega
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  rw [hj] at hp0
  have hp:=source_close (by omega : 0≤m_2) hp0
  Exists aud_input audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_15_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_4
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  EX aud_input_2 : (List Int), EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input_2 = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input_2))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= (m_2 + 1)) ” &&
  “ ((m_2 + 1) <= full_3) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input_2 skill) ” &&
  “ (SortedPeopleState aud_input_2 order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input_2 skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 (m_2 + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hj:j=p:=by omega
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  rw [hj] at hp0
  have hp:=source_close (by omega : 0≤m_2) hp0
  Exists aud_input audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_15_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_5
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  EX aud_input_2 : (List Int), EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input_2 = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input_2))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= (m_2 + 1)) ” &&
  “ ((m_2 + 1) <= full_3) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input_2 skill) ” &&
  “ (SortedPeopleState aud_input_2 order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input_2 skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 (m_2 + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hj:j=p:=by omega
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  rw [hj] at hp0
  have hp:=source_close (by omega : 0≤m_2) hp0
  Exists aud_input audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_15_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_6
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  EX aud_input_2 : (List Int), EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input_2 = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input_2))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_3 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_3) ” &&
  “ (full_3 <= 128) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < n) ” &&
  “ ((0 : Int) <= (m_2 + 1)) ” &&
  “ ((m_2 + 1) <= full_3) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input_2 skill) ” &&
  “ (SortedPeopleState aud_input_2 order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input_2 skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 (m_2 + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hj:j=p:=by omega
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  rw [hj] at hp0
  have hp:=source_close (by omega : 0≤m_2) hp0
  Exists aud_input audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_15_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_15_7
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full dp 128 dp_values)
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values)
|--
  EX aud_input_2 : (List Int), EX audience_sorted_2 : (List Int), EX order_sorted_2 : (List Int), EX dp_values_2 : (List Int), EX ndp_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input_2 = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input_2))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= full_2) ” &&
  “ (rank = ((n - 1) - i)) ” &&
  “ ((0 : Int) <= rank) ” &&
  “ (rank < n) ” &&
  “ (person = (Znth rank order_sorted_2 (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud_input_2 skill) ” &&
  “ (SortedPeopleState aud_input_2 order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud_input_2 skill order_sorted_2 p k i dp_values_2) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted_2 order_sorted_2 skill p k i dp_values_2 ndp_values_2 (m + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_2 (0 : Int)))) ∧ ((Znth q ndp_values_2 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_2)
  ** (naive_C_Rules.IntArray.full order n order_sorted_2)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_2)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_2)
  have he:Znth m dp_values TeamNegInf=Znth m dp_values 0:=Znth_indep _ _ _ _ (by omega)
  have hz:Znth m dp_values TeamNegInf=TeamNegInf:=by rw [he]; exact PreH1
  have hp0:BoundedTeamNextRowProgress audience_sorted order_sorted skill p k i dp_values ndp_values m:=by assumption
  have hp:=source_skip hz hp0
  Exists aud_input audience_sorted order_sorted dp_values ndp_values
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_manual
