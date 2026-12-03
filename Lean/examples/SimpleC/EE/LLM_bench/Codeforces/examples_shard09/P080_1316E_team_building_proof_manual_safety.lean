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
local instance safety_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance safety_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance safety_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

private theorem quot_nonnegative (a b : Int) (ha : 0 ≤ a) : Z.quot a b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha

private theorem flat_index_bounds {person p j n:Int} (hp:0≤p) (hr:0≤person ∧ person<n) (hj:0≤j ∧ j<p) :
    0≤person*p+j ∧ person*p+j<n*p := by
  constructor <;> nlinarith [mul_nonneg hr.1 hp, mul_nonneg (show 0≤n-person-1 by omega) hp]

theorem proof_of_solver_safety_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_1
  left
  intro aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "full" ) )) # Int |->_)
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full_shape dp 128)
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
|--
  “ ((signed_last_nbits ((1 * (Z.pow (2) (p)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (p)))) (32))) ” &&
  “ (p <= 31) ” &&
  “ ((0 : Int) <= p) ”
  have hb:=power_bounds (p:=p) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_35 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_35 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_35
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_36 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_36 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_36
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_37 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_37 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_37
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_38 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_38 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_38
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_39 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_39 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_39
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_40 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_40 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_40
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "dp" ) )) # Ptr |-> (dp))
  ** ((( &( "ndp" ) )) # Ptr |-> (ndp))
  ** ((( &( "full" ) )) # Int |-> (full_3))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "m" ) )) # Int |-> (m_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "rank" ) )) # Int |-> (rank_2))
  ** ((( &( "person" ) )) # Int |-> (person_2))
  ** ((( &( "used" ) )) # Int |-> (used))
  ** ((( &( "aud" ) )) # Int |-> (aud_2))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_3)
|--
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_65 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_65 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_65
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |->_)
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
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_67 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_67 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_67
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |->_)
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
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_69 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_69 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_69
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |->_)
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
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_71 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_71 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_71
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |->_)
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
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_73 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_73 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_73
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |->_)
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
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_solver_safety_wit_75 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_75 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_75
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change ((( &( "nm" ) )) # Int |->_)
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
  “ ((signed_last_nbits ((1 * (Z.pow (2) (j)))) (32)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (j)))) (32))) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
  have hb:=power_bounds (p:=j) (by omega)
  simp only [one_mul]
  rw [signed_small _ ⟨by omega,hb.2⟩]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_manual
