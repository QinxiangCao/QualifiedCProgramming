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
local instance role_write_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance role_write_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance role_write_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

private theorem quot_nonnegative (a b : Int) (ha : 0 ≤ a) : Z.quot a b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha

private theorem flat_index_bounds {person p j n:Int} (hp:0≤p) (hr:0≤person ∧ person<n) (hj:0≤j ∧ j<p) :
    0≤person*p+j ∧ person*p+j<n*p := by
  constructor <;> nlinarith [mul_nonneg hr.1 hp, mul_nonneg (show 0≤n-person-1 by omega) hp]

theorem proof_of_solver_entail_wit_16_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_1
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full ndp 128 ((@replace_Znth Int) ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))) (ndp_values_3)))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
|--
  EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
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
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_4 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 m_2 (j + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ” &&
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
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hfull:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hd:Zlength dp_values_3=128:=by assumption
  have hnd:Zlength ndp_values_3=128:=by assumption
  have hmask:0≤m_2 ∧ m_2<Z.pow 2 p:=by omega
  have heold:Znth m_2 dp_values_3 TeamNegInf=Znth m_2 dp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  have hfinite:Znth m_2 dp_values_3 0≠TeamNegInf:=by assumption
  have hfinite':Znth m_2 dp_values_3 TeamNegInf≠TeamNegInf:=by rw [heold]; exact hfinite
  have htable:BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3:=by assumption
  have hlive:=live_zero_bounds (aud:=aud_input) (original:=order_values) (sorted:=audience_sorted_3) (order:=order_sorted_3)
    (n:=n) (p:=p) (k:=k) (i:=i_2) (source:=m_2) __default dp_values_3
    (by omega) (by assumption) (by assumption) (by assumption) (by assumption) (by omega)
    (by assumption) (by assumption) (by assumption) (by assumption) hmask (by omega) htable hfinite
  have hpair:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hpow:=power_bounds (p:=j) (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by
    rw [shift_one_pow j (by omega),signed_small _ ⟨by omega,hpow.2⟩]
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  have hbit:Z.testbit m_2 j=false:=by
    apply land_pow_zero (by omega)
    rw [←he]
    assumption
  have hskill:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskill (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  have hbound:=score_limit (by omega : n≤100000) (by omega : i_2<n) hlive ⟨by omega,hsb.2⟩
  have hrank2:rank_2=n-1-i_2:=by assumption
  have hperson2:person_2=Znth (n-1-i_2) order_sorted_3 0:=by
    rw [←hrank2]
    assumption
  have hscore:(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)=Znth m_2 dp_values_3 TeamNegInf+
      Znth j (Znth (Znth (Zlength order_sorted_3-1-i_2) order_sorted_3 0) skill []) 0:=by
    rw [heold]
    congr 1
    exact flat_role_score (aud:=aud_input) (k:=k) (n:=n) (p:=p) (i:=i_2) (person:=person_2) (role:=j) __default (by omega) (by assumption) (by assumption)
      (by assumption) (by assumption) hperson2 (by omega) (by omega)
  have ht:=mask_set_bounds hmask (show 0≤j ∧ j<p by omega)
  have hent:Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf=Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  rw [he] at PreH1
  have hp:=role_write (show 0≤j ∧ j<p by omega) rfl hbit hscore hfinite' ht (by omega)
    (show Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf<(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) by rw [hent]; exact PreH1) hp0
  have hnext:=replace_bounds (by omega : full_3≤Zlength ndp_values_3) (show 0≤(Z.lor m_2 (Z.pow 2 j)) ∧ (Z.lor m_2 (Z.pow 2 j))<full_3 by omega)
    (show -1152921504606846976≤(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ∧ (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)≤100000000000000 from ⟨le_of_lt hbound.1,hbound.2⟩)
    (fun q hq => ⟨(hpair q hq).1.2,(hpair q hq).2⟩)
  have hb:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0) ∧
      Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0≤100000000000000:=by
    intro q hq
    exact ⟨⟨(hpair q hq).1.1,(hnext q hq).1⟩,(hnext q hq).2⟩
  have hlen:=Zlength_replace_Znth (l:=ndp_values_3) (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)
  rw [he]
  Exists audience_sorted_3 order_sorted_3 dp_values_3 (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_16_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_2
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full ndp 128 ((@replace_Znth Int) ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))) (ndp_values_3)))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
|--
  EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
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
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_4 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 m_2 (j + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ” &&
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
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hfull:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hd:Zlength dp_values_3=128:=by assumption
  have hnd:Zlength ndp_values_3=128:=by assumption
  have hmask:0≤m_2 ∧ m_2<Z.pow 2 p:=by omega
  have heold:Znth m_2 dp_values_3 TeamNegInf=Znth m_2 dp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  have hfinite:Znth m_2 dp_values_3 0≠TeamNegInf:=by assumption
  have hfinite':Znth m_2 dp_values_3 TeamNegInf≠TeamNegInf:=by rw [heold]; exact hfinite
  have htable:BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3:=by assumption
  have hlive:=live_zero_bounds (aud:=aud_input) (original:=order_values) (sorted:=audience_sorted_3) (order:=order_sorted_3)
    (n:=n) (p:=p) (k:=k) (i:=i_2) (source:=m_2) __default dp_values_3
    (by omega) (by assumption) (by assumption) (by assumption) (by assumption) (by omega)
    (by assumption) (by assumption) (by assumption) (by assumption) hmask (by omega) htable hfinite
  have hpair:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hpow:=power_bounds (p:=j) (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by
    rw [shift_one_pow j (by omega),signed_small _ ⟨by omega,hpow.2⟩]
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  have hbit:Z.testbit m_2 j=false:=by
    apply land_pow_zero (by omega)
    rw [←he]
    assumption
  have hskill:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskill (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  have hbound:=score_limit (by omega : n≤100000) (by omega : i_2<n) hlive ⟨by omega,hsb.2⟩
  have hrank2:rank_2=n-1-i_2:=by assumption
  have hperson2:person_2=Znth (n-1-i_2) order_sorted_3 0:=by
    rw [←hrank2]
    assumption
  have hscore:(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)=Znth m_2 dp_values_3 TeamNegInf+
      Znth j (Znth (Znth (Zlength order_sorted_3-1-i_2) order_sorted_3 0) skill []) 0:=by
    rw [heold]
    congr 1
    exact flat_role_score (aud:=aud_input) (k:=k) (n:=n) (p:=p) (i:=i_2) (person:=person_2) (role:=j) __default (by omega) (by assumption) (by assumption)
      (by assumption) (by assumption) hperson2 (by omega) (by omega)
  have ht:=mask_set_bounds hmask (show 0≤j ∧ j<p by omega)
  have hent:Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf=Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  rw [he] at PreH1
  have hp:=role_write (show 0≤j ∧ j<p by omega) rfl hbit hscore hfinite' ht (by omega)
    (show Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf<(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) by rw [hent]; exact PreH1) hp0
  have hnext:=replace_bounds (by omega : full_3≤Zlength ndp_values_3) (show 0≤(Z.lor m_2 (Z.pow 2 j)) ∧ (Z.lor m_2 (Z.pow 2 j))<full_3 by omega)
    (show -1152921504606846976≤(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ∧ (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)≤100000000000000 from ⟨le_of_lt hbound.1,hbound.2⟩)
    (fun q hq => ⟨(hpair q hq).1.2,(hpair q hq).2⟩)
  have hb:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0) ∧
      Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0≤100000000000000:=by
    intro q hq
    exact ⟨⟨(hpair q hq).1.1,(hnext q hq).1⟩,(hnext q hq).2⟩
  have hlen:=Zlength_replace_Znth (l:=ndp_values_3) (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)
  rw [he]
  Exists audience_sorted_3 order_sorted_3 dp_values_3 (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_16_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_3
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full ndp 128 ((@replace_Znth Int) ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))) (ndp_values_3)))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
|--
  EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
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
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_4 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 m_2 (j + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ” &&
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
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hfull:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hd:Zlength dp_values_3=128:=by assumption
  have hnd:Zlength ndp_values_3=128:=by assumption
  have hmask:0≤m_2 ∧ m_2<Z.pow 2 p:=by omega
  have heold:Znth m_2 dp_values_3 TeamNegInf=Znth m_2 dp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  have hfinite:Znth m_2 dp_values_3 0≠TeamNegInf:=by assumption
  have hfinite':Znth m_2 dp_values_3 TeamNegInf≠TeamNegInf:=by rw [heold]; exact hfinite
  have htable:BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3:=by assumption
  have hlive:=live_zero_bounds (aud:=aud_input) (original:=order_values) (sorted:=audience_sorted_3) (order:=order_sorted_3)
    (n:=n) (p:=p) (k:=k) (i:=i_2) (source:=m_2) __default dp_values_3
    (by omega) (by assumption) (by assumption) (by assumption) (by assumption) (by omega)
    (by assumption) (by assumption) (by assumption) (by assumption) hmask (by omega) htable hfinite
  have hpair:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hpow:=power_bounds (p:=j) (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by
    rw [shift_one_pow j (by omega),signed_small _ ⟨by omega,hpow.2⟩]
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  have hbit:Z.testbit m_2 j=false:=by
    apply land_pow_zero (by omega)
    rw [←he]
    assumption
  have hskill:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskill (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  have hbound:=score_limit (by omega : n≤100000) (by omega : i_2<n) hlive ⟨by omega,hsb.2⟩
  have hrank2:rank_2=n-1-i_2:=by assumption
  have hperson2:person_2=Znth (n-1-i_2) order_sorted_3 0:=by
    rw [←hrank2]
    assumption
  have hscore:(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)=Znth m_2 dp_values_3 TeamNegInf+
      Znth j (Znth (Znth (Zlength order_sorted_3-1-i_2) order_sorted_3 0) skill []) 0:=by
    rw [heold]
    congr 1
    exact flat_role_score (aud:=aud_input) (k:=k) (n:=n) (p:=p) (i:=i_2) (person:=person_2) (role:=j) __default (by omega) (by assumption) (by assumption)
      (by assumption) (by assumption) hperson2 (by omega) (by omega)
  have ht:=mask_set_bounds hmask (show 0≤j ∧ j<p by omega)
  have hent:Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf=Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  rw [he] at PreH1
  have hp:=role_write (show 0≤j ∧ j<p by omega) rfl hbit hscore hfinite' ht (by omega)
    (show Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf<(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) by rw [hent]; exact PreH1) hp0
  have hnext:=replace_bounds (by omega : full_3≤Zlength ndp_values_3) (show 0≤(Z.lor m_2 (Z.pow 2 j)) ∧ (Z.lor m_2 (Z.pow 2 j))<full_3 by omega)
    (show -1152921504606846976≤(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ∧ (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)≤100000000000000 from ⟨le_of_lt hbound.1,hbound.2⟩)
    (fun q hq => ⟨(hpair q hq).1.2,(hpair q hq).2⟩)
  have hb:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0) ∧
      Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0≤100000000000000:=by
    intro q hq
    exact ⟨⟨(hpair q hq).1.1,(hnext q hq).1⟩,(hnext q hq).2⟩
  have hlen:=Zlength_replace_Znth (l:=ndp_values_3) (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)
  rw [he]
  Exists audience_sorted_3 order_sorted_3 dp_values_3 (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_16_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_4
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full ndp 128 ((@replace_Znth Int) ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))) (ndp_values_3)))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
|--
  EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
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
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_4 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 m_2 (j + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ” &&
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
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hfull:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hd:Zlength dp_values_3=128:=by assumption
  have hnd:Zlength ndp_values_3=128:=by assumption
  have hmask:0≤m_2 ∧ m_2<Z.pow 2 p:=by omega
  have heold:Znth m_2 dp_values_3 TeamNegInf=Znth m_2 dp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  have hfinite:Znth m_2 dp_values_3 0≠TeamNegInf:=by assumption
  have hfinite':Znth m_2 dp_values_3 TeamNegInf≠TeamNegInf:=by rw [heold]; exact hfinite
  have htable:BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3:=by assumption
  have hlive:=live_zero_bounds (aud:=aud_input) (original:=order_values) (sorted:=audience_sorted_3) (order:=order_sorted_3)
    (n:=n) (p:=p) (k:=k) (i:=i_2) (source:=m_2) __default dp_values_3
    (by omega) (by assumption) (by assumption) (by assumption) (by assumption) (by omega)
    (by assumption) (by assumption) (by assumption) (by assumption) hmask (by omega) htable hfinite
  have hpair:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hpow:=power_bounds (p:=j) (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by
    rw [shift_one_pow j (by omega),signed_small _ ⟨by omega,hpow.2⟩]
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  have hbit:Z.testbit m_2 j=false:=by
    apply land_pow_zero (by omega)
    rw [←he]
    assumption
  have hskill:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskill (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  have hbound:=score_limit (by omega : n≤100000) (by omega : i_2<n) hlive ⟨by omega,hsb.2⟩
  have hrank2:rank_2=n-1-i_2:=by assumption
  have hperson2:person_2=Znth (n-1-i_2) order_sorted_3 0:=by
    rw [←hrank2]
    assumption
  have hscore:(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)=Znth m_2 dp_values_3 TeamNegInf+
      Znth j (Znth (Znth (Zlength order_sorted_3-1-i_2) order_sorted_3 0) skill []) 0:=by
    rw [heold]
    congr 1
    exact flat_role_score (aud:=aud_input) (k:=k) (n:=n) (p:=p) (i:=i_2) (person:=person_2) (role:=j) __default (by omega) (by assumption) (by assumption)
      (by assumption) (by assumption) hperson2 (by omega) (by omega)
  have ht:=mask_set_bounds hmask (show 0≤j ∧ j<p by omega)
  have hent:Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf=Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  rw [he] at PreH1
  have hp:=role_write (show 0≤j ∧ j<p by omega) rfl hbit hscore hfinite' ht (by omega)
    (show Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf<(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) by rw [hent]; exact PreH1) hp0
  have hnext:=replace_bounds (by omega : full_3≤Zlength ndp_values_3) (show 0≤(Z.lor m_2 (Z.pow 2 j)) ∧ (Z.lor m_2 (Z.pow 2 j))<full_3 by omega)
    (show -1152921504606846976≤(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ∧ (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)≤100000000000000 from ⟨le_of_lt hbound.1,hbound.2⟩)
    (fun q hq => ⟨(hpair q hq).1.2,(hpair q hq).2⟩)
  have hb:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0) ∧
      Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0≤100000000000000:=by
    intro q hq
    exact ⟨⟨(hpair q hq).1.1,(hnext q hq).1⟩,(hnext q hq).2⟩
  have hlen:=Zlength_replace_Znth (l:=ndp_values_3) (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)
  rw [he]
  Exists audience_sorted_3 order_sorted_3 dp_values_3 (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_16_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_5
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full ndp 128 ((@replace_Znth Int) ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))) (ndp_values_3)))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
|--
  EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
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
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_4 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 m_2 (j + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ” &&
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
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hfull:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hd:Zlength dp_values_3=128:=by assumption
  have hnd:Zlength ndp_values_3=128:=by assumption
  have hmask:0≤m_2 ∧ m_2<Z.pow 2 p:=by omega
  have heold:Znth m_2 dp_values_3 TeamNegInf=Znth m_2 dp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  have hfinite:Znth m_2 dp_values_3 0≠TeamNegInf:=by assumption
  have hfinite':Znth m_2 dp_values_3 TeamNegInf≠TeamNegInf:=by rw [heold]; exact hfinite
  have htable:BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3:=by assumption
  have hlive:=live_zero_bounds (aud:=aud_input) (original:=order_values) (sorted:=audience_sorted_3) (order:=order_sorted_3)
    (n:=n) (p:=p) (k:=k) (i:=i_2) (source:=m_2) __default dp_values_3
    (by omega) (by assumption) (by assumption) (by assumption) (by assumption) (by omega)
    (by assumption) (by assumption) (by assumption) (by assumption) hmask (by omega) htable hfinite
  have hpair:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hpow:=power_bounds (p:=j) (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by
    rw [shift_one_pow j (by omega),signed_small _ ⟨by omega,hpow.2⟩]
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  have hbit:Z.testbit m_2 j=false:=by
    apply land_pow_zero (by omega)
    rw [←he]
    assumption
  have hskill:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskill (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  have hbound:=score_limit (by omega : n≤100000) (by omega : i_2<n) hlive ⟨by omega,hsb.2⟩
  have hrank2:rank_2=n-1-i_2:=by assumption
  have hperson2:person_2=Znth (n-1-i_2) order_sorted_3 0:=by
    rw [←hrank2]
    assumption
  have hscore:(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)=Znth m_2 dp_values_3 TeamNegInf+
      Znth j (Znth (Znth (Zlength order_sorted_3-1-i_2) order_sorted_3 0) skill []) 0:=by
    rw [heold]
    congr 1
    exact flat_role_score (aud:=aud_input) (k:=k) (n:=n) (p:=p) (i:=i_2) (person:=person_2) (role:=j) __default (by omega) (by assumption) (by assumption)
      (by assumption) (by assumption) hperson2 (by omega) (by omega)
  have ht:=mask_set_bounds hmask (show 0≤j ∧ j<p by omega)
  have hent:Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf=Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  rw [he] at PreH1
  have hp:=role_write (show 0≤j ∧ j<p by omega) rfl hbit hscore hfinite' ht (by omega)
    (show Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf<(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) by rw [hent]; exact PreH1) hp0
  have hnext:=replace_bounds (by omega : full_3≤Zlength ndp_values_3) (show 0≤(Z.lor m_2 (Z.pow 2 j)) ∧ (Z.lor m_2 (Z.pow 2 j))<full_3 by omega)
    (show -1152921504606846976≤(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ∧ (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)≤100000000000000 from ⟨le_of_lt hbound.1,hbound.2⟩)
    (fun q hq => ⟨(hpair q hq).1.2,(hpair q hq).2⟩)
  have hb:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0) ∧
      Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0≤100000000000000:=by
    intro q hq
    exact ⟨⟨(hpair q hq).1.1,(hnext q hq).1⟩,(hnext q hq).2⟩
  have hlen:=Zlength_replace_Znth (l:=ndp_values_3) (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)
  rw [he]
  Exists audience_sorted_3 order_sorted_3 dp_values_3 (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_16_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_16_6
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full ndp 128 ((@replace_Znth Int) ((Z.lor m_2 (signed_last_nbits ((Z.shiftl 1 j)) (32)))) (((Znth m_2 dp_values_3 (0 : Int)) + (Znth ((person_2 * p) + j) (List.flatten (skill)) (0 : Int)))) (ndp_values_3)))
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_3)
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted_3)
  ** (naive_C_Rules.IntArray.full order n order_sorted_3)
|--
  EX audience_sorted_4 : (List Int), EX order_sorted_4 : (List Int), EX dp_values_4 : (List Int), EX ndp_values_4 : (List Int),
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
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= p) ” &&
  “ (rank_2 = ((n - 1) - i_2)) ” &&
  “ ((0 : Int) <= rank_2) ” &&
  “ (rank_2 < n) ” &&
  “ (person_2 = (Znth rank_2 order_sorted_4 (0 : Int))) ” &&
  “ ((0 : Int) <= person_2) ” &&
  “ (person_2 < n) ” &&
  “ (BitCount m_2 used) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= 7) ” &&
  “ (aud_2 = (i_2 - used)) ” &&
  “ ((Znth m_2 dp_values_4 (0 : Int)) ≠ (-1152921504606846976)) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_4)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_4)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_4)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_4)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_4 order_sorted_4) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_4 p k i_2 dp_values_4) ” &&
  “ (BoundedTeamRoleUpdateProgress audience_sorted_4 order_sorted_4 skill p k i_2 dp_values_4 ndp_values_4 m_2 (j + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_4 (0 : Int))) ∧ ((Znth q audience_sorted_4 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_4 (0 : Int))) ∧ ((Znth q order_sorted_4 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_3)) -> (((((-1152921504606846976) <= (Znth q dp_values_4 (0 : Int))) ∧ ((Znth q dp_values_4 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_4 (0 : Int)))) ∧ ((Znth q ndp_values_4 (0 : Int)) <= 100000000000000))) ” &&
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
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_4)
  ** (naive_C_Rules.IntArray.full order n order_sorted_4)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_4)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_4)
  have hfull:full_3=Z.pow 2 p:=by rw [←shift_one_pow p (by omega)]; assumption
  have hd:Zlength dp_values_3=128:=by assumption
  have hnd:Zlength ndp_values_3=128:=by assumption
  have hmask:0≤m_2 ∧ m_2<Z.pow 2 p:=by omega
  have heold:Znth m_2 dp_values_3 TeamNegInf=Znth m_2 dp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  have hfinite:Znth m_2 dp_values_3 0≠TeamNegInf:=by assumption
  have hfinite':Znth m_2 dp_values_3 TeamNegInf≠TeamNegInf:=by rw [heold]; exact hfinite
  have htable:BoundedTeamDPTable aud_input skill order_sorted_3 p k i_2 dp_values_3:=by assumption
  have hlive:=live_zero_bounds (aud:=aud_input) (original:=order_values) (sorted:=audience_sorted_3) (order:=order_sorted_3)
    (n:=n) (p:=p) (k:=k) (i:=i_2) (source:=m_2) __default dp_values_3
    (by omega) (by assumption) (by assumption) (by assumption) (by assumption) (by omega)
    (by assumption) (by assumption) (by assumption) (by assumption) hmask (by omega) htable hfinite
  have hpair:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values_3 0) ∧ Znth q ndp_values_3 0≤100000000000000:=by assumption
  have hpow:=power_bounds (p:=j) (by omega)
  have he:signed_last_nbits (Z.shiftl 1 j) 32=Z.pow 2 j:=by
    rw [shift_one_pow j (by omega),signed_small _ ⟨by omega,hpow.2⟩]
  have hp0:BoundedTeamRoleUpdateProgress audience_sorted_3 order_sorted_3 skill p k i_2 dp_values_3 ndp_values_3 m_2 j:=by assumption
  have hbit:Z.testbit m_2 j=false:=by
    apply land_pow_zero (by omega)
    rw [←he]
    assumption
  have hskill:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000:=by assumption
  have hsb:=hskill (person_2*p+j) (flat_index_bounds (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  have hbound:=score_limit (by omega : n≤100000) (by omega : i_2<n) hlive ⟨by omega,hsb.2⟩
  have hrank2:rank_2=n-1-i_2:=by assumption
  have hperson2:person_2=Znth (n-1-i_2) order_sorted_3 0:=by
    rw [←hrank2]
    assumption
  have hscore:(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)=Znth m_2 dp_values_3 TeamNegInf+
      Znth j (Znth (Znth (Zlength order_sorted_3-1-i_2) order_sorted_3 0) skill []) 0:=by
    rw [heold]
    congr 1
    exact flat_role_score (aud:=aud_input) (k:=k) (n:=n) (p:=p) (i:=i_2) (person:=person_2) (role:=j) __default (by omega) (by assumption) (by assumption)
      (by assumption) (by assumption) hperson2 (by omega) (by omega)
  have ht:=mask_set_bounds hmask (show 0≤j ∧ j<p by omega)
  have hent:Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf=Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 0:=Znth_indep _ _ _ _ (by omega)
  rw [he] at PreH1
  have hp:=role_write (show 0≤j ∧ j<p by omega) rfl hbit hscore hfinite' ht (by omega)
    (show Znth (Z.lor m_2 (Z.pow 2 j)) ndp_values_3 TeamNegInf<(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) by rw [hent]; exact PreH1) hp0
  have hnext:=replace_bounds (by omega : full_3≤Zlength ndp_values_3) (show 0≤(Z.lor m_2 (Z.pow 2 j)) ∧ (Z.lor m_2 (Z.pow 2 j))<full_3 by omega)
    (show -1152921504606846976≤(Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ∧ (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)≤100000000000000 from ⟨le_of_lt hbound.1,hbound.2⟩)
    (fun q hq => ⟨(hpair q hq).1.2,(hpair q hq).2⟩)
  have hb:∀q:Int,0≤q ∧ q<full_3 →
      ((-1152921504606846976≤Znth q dp_values_3 0 ∧ Znth q dp_values_3 0≤100000000000000) ∧
      -1152921504606846976≤Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0) ∧
      Znth q (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3) 0≤100000000000000:=by
    intro q hq
    exact ⟨⟨(hpair q hq).1.1,(hnext q hq).1⟩,(hnext q hq).2⟩
  have hlen:=Zlength_replace_Znth (l:=ndp_values_3) (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0)
  rw [he]
  Exists audience_sorted_3 order_sorted_3 dp_values_3 (replace_Znth (Z.lor m_2 (Z.pow 2 j)) (Znth m_2 dp_values_3 0+Znth (person_2*p+j) skill.flatten 0) ndp_values_3)
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_manual
