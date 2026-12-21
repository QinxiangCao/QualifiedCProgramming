import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal
set_option maxHeartbeats 180000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



set_option maxErrors 1000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem packed_bounds (n b v:Int) (hn:0<n) (hb:0≤b ∧ b<17) (hv:0≤v ∧ v<4*n):
    0≤b*4*n+v ∧ b*4*n+v<68*n:=by
  have hlo:0≤b*n:=mul_nonneg hb.1 (by omega)
  have hhi:b*n≤16*n:=mul_le_mul_of_nonneg_right (show b≤16 by omega) (by omega)
  constructor <;> nlinarith only[hlo,hhi,hv.1,hv.2]



theorem proof_of_pull_safety_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_8
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H31.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H31.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int)) <= INT_MAX) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((INT_MIN) <= ((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_9
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H31.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H31.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int))) <= INT_MAX) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((INT_MIN) <= ((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_16 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_16 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_16
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int)) <= INT_MAX) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((INT_MIN) <= ((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_17 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_17
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int))) <= INT_MAX) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((INT_MIN) <= ((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_22 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_22 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_22
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int)) <= INT_MAX) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((INT_MIN) <= ((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_23 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_23 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_23
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int))) <= INT_MAX) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((INT_MIN) <= ((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_32 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_32 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_32
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int)))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= (((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_33 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_33 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_33
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_34 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_34 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_34
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_39 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_39 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_39
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int)))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= (((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_40 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_40 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_40
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_41 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_41 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_41
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_46 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_46 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_46
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int)))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= (((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_47 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_47 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_47
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_48 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_48 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_48
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_53 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_53 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_53
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int)))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= (((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_54 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_54 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_54
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_safety_wit_55 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_55 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_safety_wit_55
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  obtain ⟨hpL,hsL,hcL⟩:=H32.1 (b*4*N+(v*2)) (packed_bounds N b (v*2) (by omega) (by omega) (by omega))
  obtain ⟨hpR,hsR,hcR⟩:=H32.1 (b*4*N+(v*2+1)) (packed_bounds N b (v*2+1) (by omega) (by omega) (by omega))
  have hcap: N*(N+1)/2≤5000050000:=by
    have :N*(N+1)≤10000100000:=by nlinarith only[mul_nonneg (show 0≤100000-N by omega) (show 0≤100001+N by omega)]
    omega
  have hprodLo:0≤Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0:=mul_nonneg hsL.1 hpR.1
  have hprodHi:Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0≤10000000000:=by
    have hh:=mul_le_mul hsL.2 hpR.2 hpR.1 (show 0≤N by omega)
    have hN:1≤N ∧ N≤100000:=by omega
    nlinarith only[hh,hN.1,hN.2]
  have hp0 : (((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_pull_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_1
  left
  intro N PP SP CP LP pr su ct ln xs ys v H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hz:=zero_prefix N v (xs++ys) pr su ct
  have hf:=refl_frame N v 0 pr su ct
  have hsp:
    ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) (pr))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (su))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (ct))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (((2 * v) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= (0 : Int)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((0 : Int) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((0 : Int) < ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : ((0 : Int) < ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((((@Zlength Int) (xs)) + ((@Zlength Int) (ys))) <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Znth Int) (v) (ln) ((0 : Int))) = (((@Zlength Int) (xs)) + ((@Zlength Int) (ys)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (((@Znth Int) ((2 * v)) (ln) ((0 : Int))) = ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (((@Znth Int) (((2 * v) + 1)) (ln) ((0 : Int))) = ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (P073NodePrefix N (2 * v) 17 xs (pr) (su) (ct)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (P073NodePrefix N ((2 * v) + 1) 17 ys (pr) (su) (ct)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (P073NodePrefix N v (0 : Int) (xs ++ ys) (pr) (su) (ct)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073NodeFrame N v (0 : Int) pr su ct (pr) (su) (ct)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073BufferBounds N (pr) (su) (ct) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨pr,su,ct,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp heap hh⟩


theorem proof_of_pull_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_2
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hsp:
    ((( &( "R" ) )) # Int |-> (((v * 2) + 1)))
  ** ((( &( "L" ) )) # Int |-> ((v * 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
    |-- ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "L" ) )) # Int |-> ((v * 2)))
  ** ((( &( "R" ) )) # Int |-> (((v * 2) + 1)))
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : ((0 : Int) <= (((b * 4) * N) + v)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((((b * 4) * N) + v) < (68 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : ((0 : Int) <= (((b * 4) * N) + (v * 2))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : ((((b * 4) * N) + (v * 2)) < (68 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= (((b * 4) * N) + ((v * 2) + 1))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((((b * 4) * N) + ((v * 2) + 1)) < (68 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((0 : Int) <= (v * 2)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : ((v * 2) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((0 : Int) <= ((v * 2) + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((v * 2) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (N <= INT_MAX) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (N >= INT_MIN) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (b < 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (((2 * v) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp17 : ((0 : Int) <= b) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp18 : (b <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp19 : ((0 : Int) < ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp20 : ((0 : Int) < ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp21 : ((((@Zlength Int) (xs)) + ((@Zlength Int) (ys))) <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp22 : (((@Znth Int) (v) (ln) ((0 : Int))) = (((@Zlength Int) (xs)) + ((@Zlength Int) (ys)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp23 : (((@Znth Int) ((2 * v)) (ln) ((0 : Int))) = ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp24 : (((@Znth Int) (((2 * v) + 1)) (ln) ((0 : Int))) = ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp25 : (P073NodePrefix N (2 * v) 17 xs pr1 su1 ct1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp26 : (P073NodePrefix N ((2 * v) + 1) 17 ys pr1 su1 ct1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp27 : (P073NodePrefix N v b (xs ++ ys) pr1 su1 ct1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp28 : (P073NodeFrame N v b pr su ct pr1 su1 ct1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp29 : (P073BufferBounds N pr1 su1 ct1 ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hsp heap hh⟩


theorem proof_of_pull_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_3_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_3_1
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hpr1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength PP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hpr1:Zlength pr1=68*N:=by simpa only[Zlength_replace_Znth] using hpr1Actual
  have hsu1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength SP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hsu1:Zlength su1=68*N:=by simpa only[Zlength_replace_Znth] using hsu1Actual
  have hct1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))=68*N ”:=by
      prop_apply (naive_C_Rules.Int64Array.full_Zlength CP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hct1:Zlength ct1=68*N:=by simpa only[Zlength_replace_Znth] using hct1Actual
  have hlenL:Znth (v*2) ln 0=Zlength xs:=by simpa only[show 2*v=v*2 by omega] using H26
  have hlenR:Znth (v*2+1) ln 0=Zlength ys:=by simpa only[show 2*v=v*2 by omega] using H27
  have hl:=H28 b (by omega)
  have hr:=H29 b (by omega)
  simp only[show 2*v=v*2 by omega] at hl hr
  have hsum:P073Summary b (xs++ys) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0):=by
    apply summary_app b xs ys _ _ _ _ _ _ _ _ hl hr
    · left;constructor <;> omega
    · left;constructor <;> omega
  have hp:=node_write N v b (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) (xs++ys) pr1 su1 ct1 (by omega) (by omega)
    ⟨hpr1,hsu1,hct1⟩ H30 hsum
  have hf:=frame_write N v b (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) pr su ct pr1 su1 ct1 (by omega) (by omega) H31
  have hbuf:=buffer_write N (b*4*N+v) b (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) (xs++ys) pr1 su1 ct1 ln
    (by nlinarith) (by omega) (by rw[Zlength_app];omega) H32 hsum
  have hl':=node_preserve N v (2*v) b 17 (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) xs pr1 su1 ct1
    (by omega) (by omega) (by omega) (by omega) H28
  have hr':=node_preserve N v (2*v+1) b 17 (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ys pr1 su1 ct1
    (by omega) (by omega) (by omega) (by omega) H29
  have hsp:
    (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (((2 * v) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= (b + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((b + 1) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((0 : Int) < ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : ((0 : Int) < ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((((@Zlength Int) (xs)) + ((@Zlength Int) (ys))) <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Znth Int) (v) (ln) ((0 : Int))) = (((@Zlength Int) (xs)) + ((@Zlength Int) (ys)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (((@Znth Int) ((2 * v)) (ln) ((0 : Int))) = ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (((@Znth Int) (((2 * v) + 1)) (ln) ((0 : Int))) = ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (P073NodePrefix N (2 * v) 17 xs (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (P073NodePrefix N ((2 * v) + 1) 17 ys (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (P073NodePrefix N v (b + 1) (xs ++ ys) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073NodeFrame N v (b + 1) pr su ct (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073BufferBounds N (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1,replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1,replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp heap hh⟩


theorem proof_of_pull_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_3_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_3_2
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hpr1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength PP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hpr1:Zlength pr1=68*N:=by simpa only[Zlength_replace_Znth] using hpr1Actual
  have hsu1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength SP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hsu1:Zlength su1=68*N:=by simpa only[Zlength_replace_Znth] using hsu1Actual
  have hct1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))=68*N ”:=by
      prop_apply (naive_C_Rules.Int64Array.full_Zlength CP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hct1:Zlength ct1=68*N:=by simpa only[Zlength_replace_Znth] using hct1Actual
  have hlenL:Znth (v*2) ln 0=Zlength xs:=by simpa only[show 2*v=v*2 by omega] using H26
  have hlenR:Znth (v*2+1) ln 0=Zlength ys:=by simpa only[show 2*v=v*2 by omega] using H27
  have hl:=H28 b (by omega)
  have hr:=H29 b (by omega)
  simp only[show 2*v=v*2 by omega] at hl hr
  have hsum:P073Summary b (xs++ys) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0):=by
    apply summary_app b xs ys _ _ _ _ _ _ _ _ hl hr
    · left;constructor <;> omega
    · right;constructor <;> omega
  have hp:=node_write N v b (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) (xs++ys) pr1 su1 ct1 (by omega) (by omega)
    ⟨hpr1,hsu1,hct1⟩ H30 hsum
  have hf:=frame_write N v b (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) pr su ct pr1 su1 ct1 (by omega) (by omega) H31
  have hbuf:=buffer_write N (b*4*N+v) b (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) (xs++ys) pr1 su1 ct1 ln
    (by nlinarith) (by omega) (by rw[Zlength_app];omega) H32 hsum
  have hl':=node_preserve N v (2*v) b 17 (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) xs pr1 su1 ct1
    (by omega) (by omega) (by omega) (by omega) H28
  have hr':=node_preserve N v (2*v+1) b 17 (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ys pr1 su1 ct1
    (by omega) (by omega) (by omega) (by omega) H29
  have hsp:
    (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) pr1 (0 : Int)))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (((2 * v) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= (b + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((b + 1) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((0 : Int) < ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : ((0 : Int) < ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((((@Zlength Int) (xs)) + ((@Zlength Int) (ys))) <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Znth Int) (v) (ln) ((0 : Int))) = (((@Zlength Int) (xs)) + ((@Zlength Int) (ys)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (((@Znth Int) ((2 * v)) (ln) ((0 : Int))) = ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (((@Znth Int) (((2 * v) + 1)) (ln) ((0 : Int))) = ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (P073NodePrefix N (2 * v) 17 xs (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (P073NodePrefix N ((2 * v) + 1) 17 ys (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (P073NodePrefix N v (b + 1) (xs ++ ys) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073NodeFrame N v (b + 1) pr su ct (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073BufferBounds N (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + Znth (b*4*N+(v*2+1)) pr1 0) pr1,replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1,replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp heap hh⟩


theorem proof_of_pull_entail_wit_3_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_3_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_3_3
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hpr1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength PP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hpr1:Zlength pr1=68*N:=by simpa only[Zlength_replace_Znth] using hpr1Actual
  have hsu1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength SP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hsu1:Zlength su1=68*N:=by simpa only[Zlength_replace_Znth] using hsu1Actual
  have hct1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))=68*N ”:=by
      prop_apply (naive_C_Rules.Int64Array.full_Zlength CP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hct1:Zlength ct1=68*N:=by simpa only[Zlength_replace_Znth] using hct1Actual
  have hlenL:Znth (v*2) ln 0=Zlength xs:=by simpa only[show 2*v=v*2 by omega] using H26
  have hlenR:Znth (v*2+1) ln 0=Zlength ys:=by simpa only[show 2*v=v*2 by omega] using H27
  have hl:=H28 b (by omega)
  have hr:=H29 b (by omega)
  simp only[show 2*v=v*2 by omega] at hl hr
  have hsum:P073Summary b (xs++ys) (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0):=by
    apply summary_app b xs ys _ _ _ _ _ _ _ _ hl hr
    · right;constructor <;> omega
    · left;constructor <;> omega
  have hp:=node_write N v b (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) (xs++ys) pr1 su1 ct1 (by omega) (by omega)
    ⟨hpr1,hsu1,hct1⟩ H30 hsum
  have hf:=frame_write N v b (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) pr su ct pr1 su1 ct1 (by omega) (by omega) H31
  have hbuf:=buffer_write N (b*4*N+v) b (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) (xs++ys) pr1 su1 ct1 ln
    (by nlinarith) (by omega) (by rw[Zlength_app];omega) H32 hsum
  have hl':=node_preserve N v (2*v) b 17 (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) xs pr1 su1 ct1
    (by omega) (by omega) (by omega) (by omega) H28
  have hr':=node_preserve N v (2*v+1) b 17 (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ys pr1 su1 ct1
    (by omega) (by omega) (by omega) (by omega) H29
  have hsp:
    (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (Znth (((b * 4) * N) + (v * 2)) su1 (0 : Int)))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (((2 * v) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= (b + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((b + 1) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((0 : Int) < ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : ((0 : Int) < ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((((@Zlength Int) (xs)) + ((@Zlength Int) (ys))) <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Znth Int) (v) (ln) ((0 : Int))) = (((@Zlength Int) (xs)) + ((@Zlength Int) (ys)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (((@Znth Int) ((2 * v)) (ln) ((0 : Int))) = ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (((@Znth Int) (((2 * v) + 1)) (ln) ((0 : Int))) = ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (P073NodePrefix N (2 * v) 17 xs (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (P073NodePrefix N ((2 * v) + 1) 17 ys (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (P073NodePrefix N v (b + 1) (xs ++ ys) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073NodeFrame N v (b + 1) pr su ct (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073BufferBounds N (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1,replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + Znth (b*4*N+v*2) su1 0) su1,replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp heap hh⟩


theorem proof_of_pull_entail_wit_3_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_3_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_entail_wit_3_4
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hpr1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength PP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hpr1:Zlength pr1=68*N:=by simpa only[Zlength_replace_Znth] using hpr1Actual
  have hsu1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength SP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hsu1:Zlength su1=68*N:=by simpa only[Zlength_replace_Znth] using hsu1Actual
  have hct1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))=68*N ”:=by
      prop_apply (naive_C_Rules.Int64Array.full_Zlength CP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hct1:Zlength ct1=68*N:=by simpa only[Zlength_replace_Znth] using hct1Actual
  have hlenL:Znth (v*2) ln 0=Zlength xs:=by simpa only[show 2*v=v*2 by omega] using H26
  have hlenR:Znth (v*2+1) ln 0=Zlength ys:=by simpa only[show 2*v=v*2 by omega] using H27
  have hl:=H28 b (by omega)
  have hr:=H29 b (by omega)
  simp only[show 2*v=v*2 by omega] at hl hr
  have hsum:P073Summary b (xs++ys) (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0):=by
    apply summary_app b xs ys _ _ _ _ _ _ _ _ hl hr
    · right;constructor <;> omega
    · right;constructor <;> omega
  have hp:=node_write N v b (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) (xs++ys) pr1 su1 ct1 (by omega) (by omega)
    ⟨hpr1,hsu1,hct1⟩ H30 hsum
  have hf:=frame_write N v b (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) pr su ct pr1 su1 ct1 (by omega) (by omega) H31
  have hbuf:=buffer_write N (b*4*N+v) b (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) (xs++ys) pr1 su1 ct1 ln
    (by nlinarith) (by omega) (by rw[Zlength_app];omega) H32 hsum
  have hl':=node_preserve N v (2*v) b 17 (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) xs pr1 su1 ct1
    (by omega) (by omega) (by omega) (by omega) H28
  have hr':=node_preserve N v (2*v+1) b 17 (Znth (b*4*N+v*2) pr1 0 + 0) (Znth (b*4*N+(v*2+1)) su1 0 + 0) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ys pr1 su1 ct1
    (by omega) (by omega) (by omega) (by omega) H29
  have hsp:
    (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((((Znth (((b * 4) * N) + (v * 2)) ct1 (0 : Int)) + (Znth (((b * 4) * N) + ((v * 2) + 1)) ct1 (0 : Int))) + ((Znth (((b * 4) * N) + (v * 2)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)) (0 : Int)) * (Znth (((b * 4) * N) + ((v * 2) + 1)) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)) (0 : Int))))) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + (v * 2)) pr1 (0 : Int)) + (0 : Int))) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (((Znth (((b * 4) * N) + ((v * 2) + 1)) su1 (0 : Int)) + (0 : Int))) (su1)))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (((2 * v) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= (b + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((b + 1) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((0 : Int) < ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : ((0 : Int) < ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((((@Zlength Int) (xs)) + ((@Zlength Int) (ys))) <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Znth Int) (v) (ln) ((0 : Int))) = (((@Zlength Int) (xs)) + ((@Zlength Int) (ys)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (((@Znth Int) ((2 * v)) (ln) ((0 : Int))) = ((@Zlength Int) (xs))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (((@Znth Int) (((2 * v) + 1)) (ln) ((0 : Int))) = ((@Zlength Int) (ys))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (P073NodePrefix N (2 * v) 17 xs (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (P073NodePrefix N ((2 * v) + 1) 17 ys (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (P073NodePrefix N v (b + 1) (xs ++ ys) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073NodeFrame N v (b + 1) pr su ct (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073BufferBounds N (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1) (replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1) (replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) pr1 0 + 0) pr1,replace_Znth (b*4*N+v) (Znth (b*4*N+(v*2+1)) su1 0 + 0) su1,replace_Znth (b*4*N+v) (Znth (b*4*N+v*2) ct1 0+Znth (b*4*N+(v*2+1)) ct1 0+Znth (b*4*N+v*2) su1 0*Znth (b*4*N+(v*2+1)) pr1 0) ct1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp heap hh⟩


theorem proof_of_pull_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.pull_return_wit_1
  left
  intro N PP SP CP LP pr su ct ln xs ys v pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hbn:0≤b*4*N:=mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hreadL (a:List Int) (value:Int):Znth (b*4*N+v*2) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+v*2) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have hreadR (a:List Int) (value:Int):Znth (b*4*N+(v*2+1)) (replace_Znth (b*4*N+v) value a) 0=Znth (b*4*N+(v*2+1)) a 0:=
    read_replace_other a _ _ value (by omega) (by omega) (by omega)
  have he:b=17:=by omega
  subst b
  have hsp:
    ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) (pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (P073NodePrefix N v 17 (xs ++ ys) (pr1) (su1) (ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (P073NodeFrame N v 17 pr su ct (pr1) (su1) (ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (P073BufferBounds N (pr1) (su1) (ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨pr1,su1,ct1,hp0,hp1,hp2,hsp heap hh⟩


theorem proof_of_build_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_entail_wit_1
  left
  intro N PP SP CP LP xs pr su ct ln v l r a H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hz:=zero_prefix N v (sublist l r xs) pr su ct
  have hf:=refl_frame N v 0 pr su ct
  have hb:=buffer_len_write N v (r-l) pr su ct ln (by omega) (by omega) H14
  have hsp:
    (naive_C_Rules.IntArray.full LP (4 * N) ((@replace_Znth Int) (v) ((r - l)) (ln)))
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct)
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** (naive_C_Rules.IntArray.full PP (68 * N) (pr))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (su))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (ct))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ((@replace_Znth Int) (v) ((r - l)) (ln))) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (v < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= l) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (r = (l + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (r <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : ((0 : Int) <= (0 : Int)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((0 : Int) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((0 : Int) < 17) -> (((0 : Int) <= ((((0 : Int) * 4) * N) + v)) ∧ (((((0 : Int) * 4) * N) + v) < (68 * N)))) := by
    intro hlt;exact packed_bounds N (0) v (by omega) (by omega) (by omega)
  have hp10 : (((@Zlength Int) (xs)) = N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (((@Zlength Int) (ln)) = (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < N)) -> (((0 : Int) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (P073Layout N v l r) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (P073ZeroTree N v l r pr su ct ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073NodePrefix N v (0 : Int) ((@sublist Int) (l) (r) (xs)) (pr) (su) (ct)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073NodeFrame N v (0 : Int) pr su ct (pr) (su) (ct)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp17 : (P073BufferBounds N (pr) (su) (ct) ((@replace_Znth Int) (v) ((r - l)) (ln))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨pr,su,ct,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩


theorem proof_of_build_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_entail_wit_2_1
  left
  intro N PP SP CP LP xs pr su ct ln v l r a pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hsingle:sublist l r xs=[Znth l xs 0]:=by
    have he:r=l+1:=by omega
    rw[he];exact sublist_single 0 l xs (by omega)
  have hx:=H14 l (by omega)
  have he:=bit_extract (Znth l xs 0) b hx.1 (by omega)
  have hbit:=indicator_bounds (Z.testbit (Znth l xs 0) b)
  have hi:P073Indicator (Z.testbit (Znth l xs 0) b)=1:=by omega
  have hsum:P073Summary b (sublist l r xs) (1) (1) (1):=by
    rw[hsingle]
    have hs:=summary_singleton b (Znth l xs 0)
    rw[hi] at hs
    exact hs
  have hpr1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (pr1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (su1)))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (ct1)))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ((@replace_Znth Int) (v) ((r - l)) (ln)))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (pr1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength PP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (pr1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hpr1:Zlength pr1=68*N:=by simpa only[Zlength_replace_Znth] using hpr1Actual
  have hsu1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (su1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (su1)))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (ct1)))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ((@replace_Znth Int) (v) ((r - l)) (ln)))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (su1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength SP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (su1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hsu1:Zlength su1=68*N:=by simpa only[Zlength_replace_Znth] using hsu1Actual
  have hct1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (ct1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (su1)))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (ct1)))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ((@replace_Znth Int) (v) ((r - l)) (ln)))
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (ct1)))=68*N ”:=by
      prop_apply (naive_C_Rules.Int64Array.full_Zlength CP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (ct1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hct1:Zlength ct1=68*N:=by simpa only[Zlength_replace_Znth] using hct1Actual
  have hp:=node_write N v b (1) (1) (1) (sublist l r xs) pr1 su1 ct1
    (by omega) (by omega) ⟨hpr1,hsu1,hct1⟩ H17 hsum
  have hf:=frame_write N v b (1) (1) (1) pr su ct pr1 su1 ct1 (by omega) (by omega) H18
  have hb:=buffer_write N (b*4*N+v) b (1) (1) (1) (sublist l r xs) pr1 su1 ct1 (replace_Znth v (r-l) ln)
    (by nlinarith) (by omega) (by rw[hsingle];change 1≤N;omega) H19 hsum
  have hsp:
    (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (su1)))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) (1) (ct1)))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ((@replace_Znth Int) (v) ((r - l)) (ln)))
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** (naive_C_Rules.IntArray.full PP (68 * N) (replace_Znth (b*4*N+v) (1) pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (replace_Znth (b*4*N+v) (1) su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (replace_Znth (b*4*N+v) (1) ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ((@replace_Znth Int) (v) ((r - l)) (ln))) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (v < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= l) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (r = (l + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (r <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : ((0 : Int) <= (b + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((b + 1) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((b + 1) < 17) -> (((0 : Int) <= ((((b + 1) * 4) * N) + v)) ∧ (((((b + 1) * 4) * N) + v) < (68 * N)))) := by
    intro hlt;exact packed_bounds N (b+1) v (by omega) (by omega) (by omega)
  have hp10 : (((@Zlength Int) (xs)) = N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (((@Zlength Int) (ln)) = (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < N)) -> (((0 : Int) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (P073Layout N v l r) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (P073ZeroTree N v l r pr su ct ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073NodePrefix N v (b + 1) ((@sublist Int) (l) (r) (xs)) (replace_Znth (b*4*N+v) (1) pr1) (replace_Znth (b*4*N+v) (1) su1) (replace_Znth (b*4*N+v) (1) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073NodeFrame N v (b + 1) pr su ct (replace_Znth (b*4*N+v) (1) pr1) (replace_Znth (b*4*N+v) (1) su1) (replace_Znth (b*4*N+v) (1) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp17 : (P073BufferBounds N (replace_Znth (b*4*N+v) (1) pr1) (replace_Znth (b*4*N+v) (1) su1) (replace_Znth (b*4*N+v) (1) ct1) ((@replace_Znth Int) (v) ((r - l)) (ln))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨replace_Znth (b*4*N+v) (1) pr1,replace_Znth (b*4*N+v) (1) su1,replace_Znth (b*4*N+v) (1) ct1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩


theorem proof_of_build_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_entail_wit_2_2
  left
  intro N PP SP CP LP xs pr su ct ln v l r a pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hsingle:sublist l r xs=[Znth l xs 0]:=by
    have he:r=l+1:=by omega
    rw[he];exact sublist_single 0 l xs (by omega)
  have hx:=H14 l (by omega)
  have he:=bit_extract (Znth l xs 0) b hx.1 (by omega)
  have hbit:=indicator_bounds (Z.testbit (Znth l xs 0) b)
  have hi:P073Indicator (Z.testbit (Znth l xs 0) b)=0:=by omega
  have hsum:P073Summary b (sublist l r xs) (0) (0) (0):=by
    rw[hsingle]
    have hs:=summary_singleton b (Znth l xs 0)
    rw[hi] at hs
    exact hs
  have hz:=(H16 v l r (.here _ _ _)).2 b (by omega)
  have hframe:=H18 b v (by omega) (by omega) (Or.inr (by omega))
  have hsum':P073Summary b (sublist l r xs) (Znth (b*4*N+v) pr1 0) (Znth (b*4*N+v) su1 0) (Znth (b*4*N+v) ct1 0):=by
    rw[hframe.1,hframe.2.1,hframe.2.2,hz.1,hz.2.1,hz.2.2];exact hsum
  have hp:=node_skip N v b (sublist l r xs) pr1 su1 ct1 H17 hsum'
  have hf:=frame_weaken N v b pr su ct pr1 su1 ct1 H18
  have hsp:
    (naive_C_Rules.IntArray.full a N xs)
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ((@replace_Znth Int) (v) ((r - l)) (ln)))
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** (naive_C_Rules.IntArray.full PP (68 * N) (pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ((@replace_Znth Int) (v) ((r - l)) (ln))) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (v < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= l) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (r = (l + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (r <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : ((0 : Int) <= (b + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((b + 1) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((b + 1) < 17) -> (((0 : Int) <= ((((b + 1) * 4) * N) + v)) ∧ (((((b + 1) * 4) * N) + v) < (68 * N)))) := by
    intro hlt;exact packed_bounds N (b+1) v (by omega) (by omega) (by omega)
  have hp10 : (((@Zlength Int) (xs)) = N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (((@Zlength Int) (ln)) = (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < N)) -> (((0 : Int) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (P073Layout N v l r) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (P073ZeroTree N v l r pr su ct ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073NodePrefix N v (b + 1) ((@sublist Int) (l) (r) (xs)) (pr1) (su1) (ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073NodeFrame N v (b + 1) pr su ct (pr1) (su1) (ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp17 : (P073BufferBounds N (pr1) (su1) (ct1) ((@replace_Znth Int) (v) ((r - l)) (ln))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨pr1,su1,ct1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩


theorem proof_of_build_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_return_wit_1
  left
  intro N PP SP CP LP xs pr su ct ln v l r a pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have he:b=17:=by omega
  subst b
  have hlen:Znth v (replace_Znth v (r-l) ln) 0=1:=by rw[Znth_replace_Znth_Same 0 ln v (r-l) (by omega)];omega
  have hout:=outside_trans N v l r pr su ct ln pr su ct (replace_Znth v (r-l) ln) pr1 su1 ct1 (replace_Znth v (r-l) ln)
    (outside_root_write N v l r pr su ct ln (by omega))
    (outside_node_frame N v l r pr su ct (replace_Znth v (r-l) ln) pr1 su1 ct1 H18)
  have ht:=tree_leaf N v l r xs pr1 su1 ct1 (replace_Znth v (r-l) ln) (by omega) hlen H17
  have hsp:
    ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ((@replace_Znth Int) (v) ((r - l)) (ln)))
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** (naive_C_Rules.IntArray.full PP (68 * N) (pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) (replace_Znth v (r-l) ln)) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (P073Tree N v l r xs (pr1) (su1) (ct1) (replace_Znth v (r-l) ln)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (P073OutsideTree N v l r pr su ct ln (pr1) (su1) (ct1) (replace_Znth v (r-l) ln)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (P073BufferBounds N (pr1) (su1) (ct1) (replace_Znth v (r-l) ln)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨pr1,su1,ct1,replace_Znth v (r-l) ln,hp0,hp1,hp2,hsp heap hh⟩


theorem proof_of_build_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_return_wit_2
  left
  intro N PP SP CP LP xs pr su ct ln v l r a pr_2 su_2 ct_2 ln_2 pr_3 su_3 ct_3 ln_3 pr1 su1 ct1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hquot:Z.quot (l+r) 2=(l+r)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmul:v*2=2*v:=by omega
  try simp only[hquot,hmul] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hsplit:r-l>1:=by omega
  obtain ⟨layL,layR⟩:=children_layout N v l r hsplit H21
  have boundL:=layL (2*v) l ((l+r)/2) (.here _ _ _)
  have boundR:=layR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hdis:∀w lo hi lo' hi',P073Desc (2*v) l ((l+r)/2) w lo hi → P073Desc (2*v+1) ((l+r)/2) r w lo' hi' → False:=by
    intro w lo hi lo' hi' hL hR;exact desc_siblings v l ((l+r)/2) r w lo hi lo' hi' (by omega) hL hR
  have treeL:=tree_after_disjoint N (2*v) l ((l+r)/2) (2*v+1) ((l+r)/2) r xs
    pr_2 su_2 ct_2 ln_2 pr_3 su_3 ct_3 ln_3 layL H7 hdis H5
  have treeR:=H4
  have hlen2:=length_after_child N v (2*v) l ((l+r)/2) pr su ct (replace_Znth v (r-l) ln) pr_2 su_2 ct_2 ln_2 (by omega) (by omega) H8
  have hlen3:=length_after_child N v (2*v+1) ((l+r)/2) r pr_2 su_2 ct_2 ln_2 pr_3 su_3 ct_3 ln_3 (by omega) (by omega) H5
  have hlen:Znth v ln_3 0=r-l:=by
    rw[hlen3,hlen2,Znth_replace_Znth_Same 0 ln v (r-l) (by omega)]
  have hfL:=outside_restrict N v l r (2*v) l ((l+r)/2) pr su ct (replace_Znth v (r-l) ln) pr_2 su_2 ct_2 ln_2
    (by intro w lo hi hd;exact P073Desc.left hsplit hd) H8
  have hfR:=outside_restrict N v l r (2*v+1) ((l+r)/2) r pr_2 su_2 ct_2 ln_2 pr_3 su_3 ct_3 ln_3
    (by intro w lo hi hd;exact P073Desc.right hsplit hd) H5
  have hout0:=outside_trans N v l r pr su ct ln pr su ct (replace_Znth v (r-l) ln) pr_2 su_2 ct_2 ln_2
    (outside_root_write N v l r pr su ct ln (by omega)) hfL
  have hout1:=outside_trans N v l r pr su ct ln pr_2 su_2 ct_2 ln_2 pr_3 su_3 ct_3 ln_3 hout0 hfR
  have hsL:=slice_length l ((l+r)/2) xs (by omega) (by omega)
  have hsR:=slice_length ((l+r)/2) r xs (by omega) (by omega)
  obtain ⟨lenL,prefixL⟩:=treeL (2*v) l ((l+r)/2) (.here _ _ _)
  obtain ⟨lenR,prefixR⟩:=treeR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hroot:P073NodePrefix N v 17 (sublist l r xs) pr1 su1 ct1:=by
    rw[←midpoint_split l r xs (by omega) (by omega)];exact H1
  have ht:=tree_parent N v l r xs pr_3 su_3 ct_3 ln_3 pr1 su1 ct1 (by omega) H21 hlen treeL treeR hroot H2
  have hout:=outside_trans N v l r pr su ct ln pr_3 su_3 ct_3 ln_3 pr1 su1 ct1 ln_3 hout1
    (outside_node_frame N v l r pr_3 su_3 ct_3 ln_3 pr1 su1 ct1 H2)
  have hsp:
    ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln_3)
  ** (naive_C_Rules.IntArray.full a N xs)
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** (naive_C_Rules.IntArray.full PP (68 * N) (pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) (ln_3)) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (P073Tree N v l r xs (pr1) (su1) (ct1) (ln_3)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (P073OutsideTree N v l r pr su ct ln (pr1) (su1) (ct1) (ln_3)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (P073BufferBounds N (pr1) (su1) (ct1) (ln_3)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨pr1,su1,ct1,ln_3,hp0,hp1,hp2,hsp heap hh⟩


theorem proof_of_build_partial_solve_wit_6_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_partial_solve_wit_6_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_partial_solve_wit_6_pure
  left
  intro N PP SP CP LP xs pr su ct ln v l r a H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro heap hh
  have hquot:Z.quot (l+r) 2=(l+r)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmul:v*2=2*v:=by omega
  try simp only[hquot,hmul] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  have hsplit:r-l>1:=by omega
  obtain ⟨layL,layR⟩:=children_layout N v l r hsplit H12
  have boundL:=layL (2*v) l ((l+r)/2) (.here _ _ _)
  have boundR:=layR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hdis:∀w lo hi lo' hi',P073Desc (2*v) l ((l+r)/2) w lo hi → P073Desc (2*v+1) ((l+r)/2) r w lo' hi' → False:=by
    intro w lo hi lo' hi' hL hR;exact desc_siblings v l ((l+r)/2) r w lo hi lo' hi' (by omega) hL hR
  obtain ⟨zeroL,zeroR⟩:=children_zero N v l r pr su ct ln (by omega) hsplit H13
  have hb:=buffer_len_write N v (r-l) pr su ct ln (by omega) (by omega) H14
  have hlen:Zlength (replace_Znth v (r-l) ln)=4*N:=by rw[Zlength_replace_Znth];assumption
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= (v * 2)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : ((0 : Int) <= l) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (((@Zlength Int) (xs)) = N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < N)) -> (((0 : Int) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (P073BufferBounds N pr su ct ((@replace_Znth Int) (v) ((r - l)) (ln))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (P073ZeroTree N (v * 2) l (Z.quot (l + r) 2) pr su ct ((@replace_Znth Int) (v) ((r - l)) (ln))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (P073Layout N (v * 2) l (Z.quot (l + r) 2)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Zlength Int) (((@replace_Znth Int) (v) ((r - l)) (ln)))) = (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : ((Z.quot (l + r) 2) <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (l < (Z.quot (l + r) 2)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : ((v * 2) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_build_partial_solve_wit_7_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_partial_solve_wit_7_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_partial_solve_wit_7_pure
  left
  intro N PP SP CP LP xs pr su ct ln v l r a pr1 su1 ct1 ln1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hquot:Z.quot (l+r) 2=(l+r)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmul:v*2=2*v:=by omega
  try simp only[hquot,hmul] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hsplit:r-l>1:=by omega
  obtain ⟨layL,layR⟩:=children_layout N v l r hsplit H15
  have boundL:=layL (2*v) l ((l+r)/2) (.here _ _ _)
  have boundR:=layR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hdis:∀w lo hi lo' hi',P073Desc (2*v) l ((l+r)/2) w lo hi → P073Desc (2*v+1) ((l+r)/2) r w lo' hi' → False:=by
    intro w lo hi lo' hi' hL hR;exact desc_siblings v l ((l+r)/2) r w lo hi lo' hi' (by omega) hL hR
  obtain ⟨zeroL,zeroR⟩:=children_zero N v l r pr su ct ln (by omega) hsplit H16
  have hz:=zero_after_disjoint N (2*v+1) ((l+r)/2) r (2*v) l ((l+r)/2)
    pr su ct (replace_Znth v (r-l) ln) pr1 su1 ct1 ln1 layR zeroR
    (by intro w lo hi lo' hi' hR hL;exact hdis w lo' hi' lo hi hL hR) H2
  have hlen:Zlength ln1=4*N:=by
    have hhLen:
      ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full a N xs)
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln1)
  ** ((( &( "m" ) )) # Int |-> ((Z.quot (l + r) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "a" ) )) # Ptr |-> (a))
      |-- “ Zlength ln1=4*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength LP (4*N) ln1)
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= ((v * 2) + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (r <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (((@Zlength Int) (xs)) = N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < N)) -> (((0 : Int) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (P073BufferBounds N pr1 su1 ct1 ln1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (P073ZeroTree N ((v * 2) + 1) (Z.quot (l + r) 2) r pr1 su1 ct1 ln1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (P073Layout N ((v * 2) + 1) (Z.quot (l + r) 2) r) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Zlength Int) (ln1)) = (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : ((Z.quot (l + r) 2) < r) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : ((0 : Int) <= (Z.quot (l + r) 2)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (((v * 2) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_build_partial_solve_wit_8_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_partial_solve_wit_8_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.build_partial_solve_wit_8_pure
  left
  intro N PP SP CP LP xs pr su ct ln v l r a pr_2 su_2 ct_2 ln_2 pr1 su1 ct1 ln1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hquot:Z.quot (l+r) 2=(l+r)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmul:v*2=2*v:=by omega
  try simp only[hquot,hmul] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hsplit:r-l>1:=by omega
  obtain ⟨layL,layR⟩:=children_layout N v l r hsplit H18
  have boundL:=layL (2*v) l ((l+r)/2) (.here _ _ _)
  have boundR:=layR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hdis:∀w lo hi lo' hi',P073Desc (2*v) l ((l+r)/2) w lo hi → P073Desc (2*v+1) ((l+r)/2) r w lo' hi' → False:=by
    intro w lo hi lo' hi' hL hR;exact desc_siblings v l ((l+r)/2) r w lo hi lo' hi' (by omega) hL hR
  have treeL:=tree_after_disjoint N (2*v) l ((l+r)/2) (2*v+1) ((l+r)/2) r xs
    pr_2 su_2 ct_2 ln_2 pr1 su1 ct1 ln1 layL H4 hdis H2
  have treeR:=H1
  have hlen2:=length_after_child N v (2*v) l ((l+r)/2) pr su ct (replace_Znth v (r-l) ln) pr_2 su_2 ct_2 ln_2 (by omega) (by omega) H5
  have hlen3:=length_after_child N v (2*v+1) ((l+r)/2) r pr_2 su_2 ct_2 ln_2 pr1 su1 ct1 ln1 (by omega) (by omega) H2
  have hlen:Znth v ln1 0=r-l:=by
    rw[hlen3,hlen2,Znth_replace_Znth_Same 0 ln v (r-l) (by omega)]
  have hsL:=slice_length l ((l+r)/2) xs (by omega) (by omega)
  have hsR:=slice_length ((l+r)/2) r xs (by omega) (by omega)
  obtain ⟨lenL,prefixL⟩:=treeL (2*v) l ((l+r)/2) (.here _ _ _)
  obtain ⟨lenR,prefixR⟩:=treeR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (P073BufferBounds N pr1 su1 ct1 ln1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (P073NodePrefix N ((2 * v) + 1) 17 ((@sublist Int) ((Z.quot (l + r) 2)) (r) (xs)) pr1 su1 ct1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (P073NodePrefix N (2 * v) 17 ((@sublist Int) (l) ((Z.quot (l + r) 2)) (xs)) pr1 su1 ct1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (((@Znth Int) (((2 * v) + 1)) (ln1) ((0 : Int))) = ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (xs))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (((@Znth Int) ((2 * v)) (ln1) ((0 : Int))) = ((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (xs))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Znth Int) (v) (ln1) ((0 : Int))) = (((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (xs)))) + ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (xs)))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : ((((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (xs)))) + ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (xs))))) <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : ((0 : Int) < ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (xs))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : ((0 : Int) < ((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (xs))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (((2 * v) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_update_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_entail_wit_1
  left
  intro N PP SP CP LP xs pr su ct ln v l r p x H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hz:=zero_prefix N v (sublist l r (replace_Znth p x xs)) pr su ct
  have hf:=refl_frame N v 0 pr su ct
  have hsp:
    ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) (pr))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (su))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (ct))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (v < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= l) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (p = l) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (r = (l + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (r <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((0 : Int) <= x) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (x <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : ((0 : Int) <= (0 : Int)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : ((0 : Int) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (((@Zlength Int) (xs)) = N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (((0 : Int) < 17) -> (((0 : Int) <= ((((0 : Int) * 4) * N) + v)) ∧ (((((0 : Int) * 4) * N) + v) < (68 * N)))) := by
    intro hlt;exact packed_bounds N (0) v (by omega) (by omega) (by omega)
  have hp14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < N)) -> (((0 : Int) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073Layout N v l r) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073Tree N v l r xs pr su ct ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp17 : (P073NodePrefix N v (0 : Int) ((@sublist Int) (l) (r) (((@replace_Znth Int) (p) (x) (xs)))) (pr) (su) (ct)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp18 : (P073NodeFrame N v (0 : Int) pr su ct (pr) (su) (ct)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp19 : (P073BufferBounds N (pr) (su) (ct) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨pr,su,ct,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp heap hh⟩


theorem proof_of_update_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_entail_wit_2
  left
  intro N PP SP CP LP xs pr su ct ln v l r p x pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hsingle:sublist l r (replace_Znth p x xs)=[x]:=by
    have he:p=l:=by omega
    have hr:r=l+1:=by omega
    rw[he,hr];exact singleton_update xs l x (by omega)
  have he:=bit_extract x b (by omega) (by omega)
  have hsum:P073Summary b (sublist l r (replace_Znth p x xs)) (Z.land (Z.shiftr x b) 1) (Z.land (Z.shiftr x b) 1) (Z.land (Z.shiftr x b) 1):=by
    rw[hsingle,he]
    exact summary_singleton b (x)
  have hpr1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (pr1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (su1)))
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (pr1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength PP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (pr1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hpr1:Zlength pr1=68*N:=by simpa only[Zlength_replace_Znth] using hpr1Actual
  have hsu1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (su1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (su1)))
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (su1)))=68*N ”:=by
      prop_apply (naive_C_Rules.IntArray.full_Zlength SP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (su1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hsu1:Zlength su1=68*N:=by simpa only[Zlength_replace_Znth] using hsu1Actual
  have hct1Actual:Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (ct1)))=68*N:=by
    have hhLen:
      (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (su1)))
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
      |-- “ Zlength (((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (ct1)))=68*N ”:=by
      prop_apply (naive_C_Rules.Int64Array.full_Zlength CP (68*N) (((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (ct1))))
      Intros_p hlenExtract
      exact fun _ _=>hlenExtract
    exact hhLen heap hh
  have hct1:Zlength ct1=68*N:=by simpa only[Zlength_replace_Znth] using hct1Actual
  have hp:=node_write N v b (Z.land (Z.shiftr x b) 1) (Z.land (Z.shiftr x b) 1) (Z.land (Z.shiftr x b) 1) (sublist l r (replace_Znth p x xs)) pr1 su1 ct1
    (by omega) (by omega) ⟨hpr1,hsu1,hct1⟩ H19 hsum
  have hf:=frame_write N v b (Z.land (Z.shiftr x b) 1) (Z.land (Z.shiftr x b) 1) (Z.land (Z.shiftr x b) 1) pr su ct pr1 su1 ct1 (by omega) (by omega) H20
  have hb:=buffer_write N (b*4*N+v) b (Z.land (Z.shiftr x b) 1) (Z.land (Z.shiftr x b) 1) (Z.land (Z.shiftr x b) 1) (sublist l r (replace_Znth p x xs)) pr1 su1 ct1 ln
    (by nlinarith) (by omega) (by rw[hsingle];change 1≤N;omega) H21 hsum
  have hsp:
    (naive_C_Rules.Int64Array.full CP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (ct1)))
  ** (naive_C_Rules.IntArray.full PP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (pr1)))
  ** (naive_C_Rules.IntArray.full SP (68 * N) ((@replace_Znth Int) ((((b * 4) * N) + v)) ((Z.land (Z.shiftr x b) 1)) (su1)))
  ** ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (v < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= l) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (p = l) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (r = (l + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (r <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((0 : Int) <= x) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (x <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : ((0 : Int) <= (b + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : ((b + 1) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (((@Zlength Int) (xs)) = N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (((b + 1) < 17) -> (((0 : Int) <= ((((b + 1) * 4) * N) + v)) ∧ (((((b + 1) * 4) * N) + v) < (68 * N)))) := by
    intro hlt;exact packed_bounds N (b+1) v (by omega) (by omega) (by omega)
  have hp14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < N)) -> (((0 : Int) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073Layout N v l r) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073Tree N v l r xs pr su ct ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp17 : (P073NodePrefix N v (b + 1) ((@sublist Int) (l) (r) (((@replace_Znth Int) (p) (x) (xs)))) (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) pr1) (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) su1) (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp18 : (P073NodeFrame N v (b + 1) pr su ct (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) pr1) (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) su1) (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) ct1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp19 : (P073BufferBounds N (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) pr1) (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) su1) (replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) pr1,replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) su1,replace_Znth (b*4*N+v) (Z.land (Z.shiftr x b) 1) ct1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp heap hh⟩


theorem proof_of_update_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_return_wit_1
  left
  intro N PP SP CP LP xs pr su ct ln v l r p x pr1 su1 ct1 b H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have he:b=17:=by omega
  subst b
  have hlen:Znth v ln 0=1:=by have hh:=(H18 v l r (.here _ _ _)).1;omega
  have hout:=outside_node_frame N v l r pr su ct ln pr1 su1 ct1 H20
  have ht:=tree_leaf N v l r (replace_Znth p x xs) pr1 su1 ct1 (ln) (by omega) hlen H19
  have hsp:
    ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) (pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (P073Tree N v l r ((@replace_Znth Int) (p) (x) (xs)) (pr1) (su1) (ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (P073OutsideTree N v l r pr su ct ln (pr1) (su1) (ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (P073BufferBounds N (pr1) (su1) (ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨pr1,su1,ct1,hp0,hp1,hp2,hsp heap hh⟩


theorem proof_of_update_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_return_wit_2
  left
  intro N PP SP CP LP xs pr su ct ln v l r p x pr_2 su_2 ct_2 pr1 su1 ct1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hquot:Z.quot (l+r) 2=(l+r)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmul:v*2=2*v:=by omega
  try simp only[hquot,hmul] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hsplit:r-l>1:=by omega
  obtain ⟨layL,layR⟩:=children_layout N v l r hsplit H21
  have boundL:=layL (2*v) l ((l+r)/2) (.here _ _ _)
  have boundR:=layR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hdis:∀w lo hi lo' hi',P073Desc (2*v) l ((l+r)/2) w lo hi → P073Desc (2*v+1) ((l+r)/2) r w lo' hi' → False:=by
    intro w lo hi lo' hi' hL hR;exact desc_siblings v l ((l+r)/2) r w lo hi lo' hi' (by omega) hL hR
  obtain ⟨oldL,oldR⟩:=tree_children N v l r xs pr su ct ln hsplit H22
  have treeL:=H4
  have treeR:=unchanged_child N (2*v+1) ((l+r)/2) r (2*v) l ((l+r)/2) p x xs pr su ct ln pr_2 su_2 ct_2
    (by omega) (by omega) (by assumption) layR (Or.inl (by omega))
    (by intro w lo hi lo' hi' hR hL;exact hdis w lo' hi' lo hi hL hR) oldR H5
  have hlen:=(H22 v l r (.here _ _ _)).1
  have hout1:=outside_restrict N v l r (2*v) l ((l+r)/2) pr su ct ln pr_2 su_2 ct_2 ln
    (by intro w lo hi hd;exact P073Desc.left hsplit hd) H5
  have hsL:=slice_length l ((l+r)/2) (replace_Znth p x xs) (by omega) (by rw[Zlength_replace_Znth];omega)
  have hsR:=slice_length ((l+r)/2) r (replace_Znth p x xs) (by omega) (by rw[Zlength_replace_Znth];omega)
  obtain ⟨lenL,prefixL⟩:=treeL (2*v) l ((l+r)/2) (.here _ _ _)
  obtain ⟨lenR,prefixR⟩:=treeR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hroot:P073NodePrefix N v 17 (sublist l r (replace_Znth p x xs)) pr1 su1 ct1:=by
    rw[←midpoint_split l r (replace_Znth p x xs) (by omega) (by rw[Zlength_replace_Znth];omega)];exact H1
  have ht:=tree_parent N v l r (replace_Znth p x xs) pr_2 su_2 ct_2 ln pr1 su1 ct1 (by omega) H21 hlen treeL treeR hroot H2
  have hout:=outside_trans N v l r pr su ct ln pr_2 su_2 ct_2 ln pr1 su1 ct1 ln hout1
    (outside_node_frame N v l r pr_2 su_2 ct_2 ln pr1 su1 ct1 H2)
  have hsp:
    ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) (pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (P073Tree N v l r ((@replace_Znth Int) (p) (x) (xs)) (pr1) (su1) (ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (P073OutsideTree N v l r pr su ct ln (pr1) (su1) (ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (P073BufferBounds N (pr1) (su1) (ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨pr1,su1,ct1,hp0,hp1,hp2,hsp heap hh⟩


theorem proof_of_update_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_return_wit_3
  left
  intro N PP SP CP LP xs pr su ct ln v l r p x pr_2 su_2 ct_2 pr1 su1 ct1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hquot:Z.quot (l+r) 2=(l+r)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmul:v*2=2*v:=by omega
  try simp only[hquot,hmul] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  have hsplit:r-l>1:=by omega
  obtain ⟨layL,layR⟩:=children_layout N v l r hsplit H21
  have boundL:=layL (2*v) l ((l+r)/2) (.here _ _ _)
  have boundR:=layR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hdis:∀w lo hi lo' hi',P073Desc (2*v) l ((l+r)/2) w lo hi → P073Desc (2*v+1) ((l+r)/2) r w lo' hi' → False:=by
    intro w lo hi lo' hi' hL hR;exact desc_siblings v l ((l+r)/2) r w lo hi lo' hi' (by omega) hL hR
  obtain ⟨oldL,oldR⟩:=tree_children N v l r xs pr su ct ln hsplit H22
  have treeR:=H4
  have treeL:=unchanged_child N (2*v) l ((l+r)/2) (2*v+1) ((l+r)/2) r p x xs pr su ct ln pr_2 su_2 ct_2
    (by omega) (by omega) (by assumption) layL (Or.inr (by omega)) hdis oldL H5
  have hlen:=(H22 v l r (.here _ _ _)).1
  have hout1:=outside_restrict N v l r (2*v+1) ((l+r)/2) r pr su ct ln pr_2 su_2 ct_2 ln
    (by intro w lo hi hd;exact P073Desc.right hsplit hd) H5
  have hsL:=slice_length l ((l+r)/2) (replace_Znth p x xs) (by omega) (by rw[Zlength_replace_Znth];omega)
  have hsR:=slice_length ((l+r)/2) r (replace_Znth p x xs) (by omega) (by rw[Zlength_replace_Znth];omega)
  obtain ⟨lenL,prefixL⟩:=treeL (2*v) l ((l+r)/2) (.here _ _ _)
  obtain ⟨lenR,prefixR⟩:=treeR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hroot:P073NodePrefix N v 17 (sublist l r (replace_Znth p x xs)) pr1 su1 ct1:=by
    rw[←midpoint_split l r (replace_Znth p x xs) (by omega) (by rw[Zlength_replace_Znth];omega)];exact H1
  have ht:=tree_parent N v l r (replace_Znth p x xs) pr_2 su_2 ct_2 ln pr1 su1 ct1 (by omega) H21 hlen treeL treeR hroot H2
  have hout:=outside_trans N v l r pr su ct ln pr_2 su_2 ct_2 ln pr1 su1 ct1 ln hout1
    (outside_node_frame N v l r pr_2 su_2 ct_2 ln pr1 su1 ct1 H2)
  have hsp:
    ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * N) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * N) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln)
    |-- ((( &( "n" ) )) # Int |-> (N))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * N) (pr1))
  ** (naive_C_Rules.IntArray.full SP (68 * N) (su1))
  ** (naive_C_Rules.Int64Array.full CP (68 * N) (ct1))
  ** (naive_C_Rules.IntArray.full LP (4 * N) ln) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (P073Tree N v l r ((@replace_Znth Int) (p) (x) (xs)) (pr1) (su1) (ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (P073OutsideTree N v l r pr su ct ln (pr1) (su1) (ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (P073BufferBounds N (pr1) (su1) (ct1) ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨pr1,su1,ct1,hp0,hp1,hp2,hsp heap hh⟩


theorem proof_of_update_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_partial_solve_wit_4_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_partial_solve_wit_4_pure
  left
  intro N PP SP CP LP xs pr su ct ln v l r p x H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hquot:Z.quot (l+r) 2=(l+r)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmul:v*2=2*v:=by omega
  try simp only[hquot,hmul] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hsplit:r-l>1:=by omega
  obtain ⟨layL,layR⟩:=children_layout N v l r hsplit H15
  have boundL:=layL (2*v) l ((l+r)/2) (.here _ _ _)
  have boundR:=layR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hdis:∀w lo hi lo' hi',P073Desc (2*v) l ((l+r)/2) w lo hi → P073Desc (2*v+1) ((l+r)/2) r w lo' hi' → False:=by
    intro w lo hi lo' hi' hL hR;exact desc_siblings v l ((l+r)/2) r w lo hi lo' hi' (by omega) hL hR
  obtain ⟨treeL,treeR⟩:=tree_children N v l r xs pr su ct ln hsplit H16
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= (v * 2)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : ((0 : Int) <= l) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (l <= p) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (p < (Z.quot (l + r) 2)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((0 : Int) <= x) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (x <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Zlength Int) (xs)) = N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < N)) -> (((0 : Int) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (P073BufferBounds N pr su ct ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (P073Tree N (v * 2) l (Z.quot (l + r) 2) xs pr su ct ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (P073Layout N (v * 2) l (Z.quot (l + r) 2)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : ((Z.quot (l + r) 2) <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : ((v * 2) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_update_partial_solve_wit_5_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_partial_solve_wit_5_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_partial_solve_wit_5_pure
  left
  intro N PP SP CP LP xs pr su ct ln v l r p x H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hquot:Z.quot (l+r) 2=(l+r)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmul:v*2=2*v:=by omega
  try simp only[hquot,hmul] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have hsplit:r-l>1:=by omega
  obtain ⟨layL,layR⟩:=children_layout N v l r hsplit H15
  have boundL:=layL (2*v) l ((l+r)/2) (.here _ _ _)
  have boundR:=layR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hdis:∀w lo hi lo' hi',P073Desc (2*v) l ((l+r)/2) w lo hi → P073Desc (2*v+1) ((l+r)/2) r w lo' hi' → False:=by
    intro w lo hi lo' hi' hL hR;exact desc_siblings v l ((l+r)/2) r w lo hi lo' hi' (by omega) hL hR
  obtain ⟨treeL,treeR⟩:=tree_children N v l r xs pr su ct ln hsplit H16
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= ((v * 2) + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : ((Z.quot (l + r) 2) <= p) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (p < r) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (r <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((0 : Int) <= x) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (x <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Zlength Int) (xs)) = N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < N)) -> (((0 : Int) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (P073BufferBounds N pr su ct ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (P073Tree N ((v * 2) + 1) (Z.quot (l + r) 2) r xs pr su ct ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (P073Layout N ((v * 2) + 1) (Z.quot (l + r) 2) r) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : ((0 : Int) <= (Z.quot (l + r) 2)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (((v * 2) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_update_partial_solve_wit_6_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_partial_solve_wit_6_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_partial_solve_wit_6_pure
  left
  intro N PP SP CP LP xs pr su ct ln v l r p x pr1 su1 ct1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hquot:Z.quot (l+r) 2=(l+r)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmul:v*2=2*v:=by omega
  try simp only[hquot,hmul] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hsplit:r-l>1:=by omega
  obtain ⟨layL,layR⟩:=children_layout N v l r hsplit H18
  have boundL:=layL (2*v) l ((l+r)/2) (.here _ _ _)
  have boundR:=layR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hdis:∀w lo hi lo' hi',P073Desc (2*v) l ((l+r)/2) w lo hi → P073Desc (2*v+1) ((l+r)/2) r w lo' hi' → False:=by
    intro w lo hi lo' hi' hL hR;exact desc_siblings v l ((l+r)/2) r w lo hi lo' hi' (by omega) hL hR
  obtain ⟨oldL,oldR⟩:=tree_children N v l r xs pr su ct ln hsplit H19
  have treeL:=H1
  have treeR:=unchanged_child N (2*v+1) ((l+r)/2) r (2*v) l ((l+r)/2) p x xs pr su ct ln pr1 su1 ct1
    (by omega) (by omega) (by assumption) layR (Or.inl (by omega))
    (by intro w lo hi lo' hi' hR hL;exact hdis w lo' hi' lo hi hL hR) oldR H2
  have hlen:=(H19 v l r (.here _ _ _)).1
  have hsL:=slice_length l ((l+r)/2) (replace_Znth p x xs) (by omega) (by rw[Zlength_replace_Znth];omega)
  have hsR:=slice_length ((l+r)/2) r (replace_Znth p x xs) (by omega) (by rw[Zlength_replace_Znth];omega)
  obtain ⟨lenL,prefixL⟩:=treeL (2*v) l ((l+r)/2) (.here _ _ _)
  obtain ⟨lenR,prefixR⟩:=treeR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (P073BufferBounds N pr1 su1 ct1 ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (P073NodePrefix N ((2 * v) + 1) 17 ((@sublist Int) ((Z.quot (l + r) 2)) (r) (((@replace_Znth Int) (p) (x) (xs)))) pr1 su1 ct1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (P073NodePrefix N (2 * v) 17 ((@sublist Int) (l) ((Z.quot (l + r) 2)) (((@replace_Znth Int) (p) (x) (xs)))) pr1 su1 ct1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (((@Znth Int) (((2 * v) + 1)) (ln) ((0 : Int))) = ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (((@replace_Znth Int) (p) (x) (xs))))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (((@Znth Int) ((2 * v)) (ln) ((0 : Int))) = ((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (((@replace_Znth Int) (p) (x) (xs))))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Znth Int) (v) (ln) ((0 : Int))) = (((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (((@replace_Znth Int) (p) (x) (xs)))))) + ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (((@replace_Znth Int) (p) (x) (xs)))))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : ((((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (((@replace_Znth Int) (p) (x) (xs)))))) + ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (((@replace_Znth Int) (p) (x) (xs))))))) <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : ((0 : Int) < ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (((@replace_Znth Int) (p) (x) (xs))))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : ((0 : Int) < ((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (((@replace_Znth Int) (p) (x) (xs))))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (((2 * v) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_update_partial_solve_wit_7_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_partial_solve_wit_7_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.update_partial_solve_wit_7_pure
  left
  intro N PP SP CP LP xs pr su ct ln v l r p x pr1 su1 ct1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hquot:Z.quot (l+r) 2=(l+r)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmul:v*2=2*v:=by omega
  try simp only[hquot,hmul] at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  have hsplit:r-l>1:=by omega
  obtain ⟨layL,layR⟩:=children_layout N v l r hsplit H18
  have boundL:=layL (2*v) l ((l+r)/2) (.here _ _ _)
  have boundR:=layR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hdis:∀w lo hi lo' hi',P073Desc (2*v) l ((l+r)/2) w lo hi → P073Desc (2*v+1) ((l+r)/2) r w lo' hi' → False:=by
    intro w lo hi lo' hi' hL hR;exact desc_siblings v l ((l+r)/2) r w lo hi lo' hi' (by omega) hL hR
  obtain ⟨oldL,oldR⟩:=tree_children N v l r xs pr su ct ln hsplit H19
  have treeR:=H1
  have treeL:=unchanged_child N (2*v) l ((l+r)/2) (2*v+1) ((l+r)/2) r p x xs pr su ct ln pr1 su1 ct1
    (by omega) (by omega) (by assumption) layL (Or.inr (by omega)) hdis oldL H2
  have hlen:=(H19 v l r (.here _ _ _)).1
  have hsL:=slice_length l ((l+r)/2) (replace_Znth p x xs) (by omega) (by rw[Zlength_replace_Znth];omega)
  have hsR:=slice_length ((l+r)/2) r (replace_Znth p x xs) (by omega) (by rw[Zlength_replace_Znth];omega)
  obtain ⟨lenL,prefixL⟩:=treeL (2*v) l ((l+r)/2) (.here _ _ _)
  obtain ⟨lenR,prefixR⟩:=treeR (2*v+1) ((l+r)/2) r (.here _ _ _)
  have hp0 : (1 <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (N <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (P073BufferBounds N pr1 su1 ct1 ln) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (P073NodePrefix N ((2 * v) + 1) 17 ((@sublist Int) ((Z.quot (l + r) 2)) (r) (((@replace_Znth Int) (p) (x) (xs)))) pr1 su1 ct1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (P073NodePrefix N (2 * v) 17 ((@sublist Int) (l) ((Z.quot (l + r) 2)) (((@replace_Znth Int) (p) (x) (xs)))) pr1 su1 ct1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (((@Znth Int) (((2 * v) + 1)) (ln) ((0 : Int))) = ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (((@replace_Znth Int) (p) (x) (xs))))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (((@Znth Int) ((2 * v)) (ln) ((0 : Int))) = ((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (((@replace_Znth Int) (p) (x) (xs))))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Znth Int) (v) (ln) ((0 : Int))) = (((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (((@replace_Znth Int) (p) (x) (xs)))))) + ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (((@replace_Znth Int) (p) (x) (xs)))))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : ((((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (((@replace_Znth Int) (p) (x) (xs)))))) + ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (((@replace_Znth Int) (p) (x) (xs))))))) <= N) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : ((0 : Int) < ((@Zlength Int) (((@sublist Int) ((Z.quot (l + r) 2)) (r) (((@replace_Znth Int) (p) (x) (xs))))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : ((0 : Int) < ((@Zlength Int) (((@sublist Int) (l) ((Z.quot (l + r) 2)) (((@replace_Znth Int) (p) (x) (xs))))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (((2 * v) + 1) < (4 * N)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)


theorem proof_of_solver_safety_wit_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_safety_wit_17 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_safety_wit_17
  left
  intro initial_a updates positions_data values_data size input m positions values out xs xs_2 completed pr su ct ln PP SP CP LP i all b p v ans a __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hpow:=power_bound b (by omega)
  have hshift:Z.shiftl 1 b=Z.pow 2 b:=shift_one b (by omega)
  have hcast:signed_last_nbits (Z.pow 2 b) 32=Z.pow 2 b:=(Int_signed_eq _ (by change -2147483648≤_ ∧ _≤2147483647;omega)).symm
  have hshiftcast:signed_last_nbits (Z.shiftl 1 b) 32=Z.pow 2 b:=by rw[hshift,hcast]
  have hlength:Zlength (replace_Znth p v xs_2)=size:=by rw[Zlength_replace_Znth];assumption
  have hc:=root_count size b (replace_Znth p v xs_2) pr su ct ln hlength (by omega) H26
  have hw:=tree_weighted_bound size (b+1) (replace_Znth p v xs_2) pr su ct ln (by omega) hlength (by omega) H26 H27
  have hstep:ans+Znth (b*4*size+1) ct 0*signed_last_nbits (Z.shiftl 1 b) 32=P073Weighted (replace_Znth p v xs_2) (b+1):=by
    rw[weighted_step _ b (by omega),hc,hshiftcast,H29]
  have hpositive:0≤Znth (b*4*size+1) ct 0:=(H27.1 (b*4*size+1) (by constructor <;> nlinarith)).2.2.1
  have hprod:0≤Znth (b*4*size+1) ct 0*signed_last_nbits (Z.shiftl 1 b) 32:=by rw[hshiftcast];exact mul_nonneg hpositive hpow.1
  have hp0 : ((ans + ((Znth (((b * 4) * size) + 1) ct (0 : Int)) * (signed_last_nbits ((Z.shiftl 1 b)) (32)))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= (ans + ((Znth (((b * 4) * size) + 1) ct (0 : Int)) * (signed_last_nbits ((Z.shiftl 1 b)) (32))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  rw [hshiftcast, ← hshift] at hp0 hp1
  repeat' (first | assumption | apply And.intro)


theorem proof_of_solver_safety_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_safety_wit_18 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_safety_wit_18
  left
  intro initial_a updates positions_data values_data size input m positions values out xs xs_2 completed pr su ct ln PP SP CP LP i all b p v ans a __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hpow:=power_bound b (by omega)
  have hshift:Z.shiftl 1 b=Z.pow 2 b:=shift_one b (by omega)
  have hcast:signed_last_nbits (Z.pow 2 b) 32=Z.pow 2 b:=(Int_signed_eq _ (by change -2147483648≤_ ∧ _≤2147483647;omega)).symm
  have hshiftcast:signed_last_nbits (Z.shiftl 1 b) 32=Z.pow 2 b:=by rw[hshift,hcast]
  have hlength:Zlength (replace_Znth p v xs_2)=size:=by rw[Zlength_replace_Znth];assumption
  have hc:=root_count size b (replace_Znth p v xs_2) pr su ct ln hlength (by omega) H26
  have hw:=tree_weighted_bound size (b+1) (replace_Znth p v xs_2) pr su ct ln (by omega) hlength (by omega) H26 H27
  have hstep:ans+Znth (b*4*size+1) ct 0*signed_last_nbits (Z.shiftl 1 b) 32=P073Weighted (replace_Znth p v xs_2) (b+1):=by
    rw[weighted_step _ b (by omega),hc,hshiftcast,H29]
  have hpositive:0≤Znth (b*4*size+1) ct 0:=(H27.1 (b*4*size+1) (by constructor <;> nlinarith)).2.2.1
  have hprod:0≤Znth (b*4*size+1) ct 0*signed_last_nbits (Z.shiftl 1 b) 32:=by rw[hshiftcast];exact mul_nonneg hpositive hpow.1
  have hp0 : (((Znth (((b * 4) * size) + 1) ct (0 : Int)) * (signed_last_nbits ((Z.shiftl 1 b)) (32))) <= 9223372036854775807) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Znth (((b * 4) * size) + 1) ct (0 : Int)) * (signed_last_nbits ((Z.shiftl 1 b)) (32)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  rw [hshiftcast, ← hshift] at hp0 hp1
  repeat' (first | assumption | apply And.intro)


theorem proof_of_solver_safety_wit_19 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_safety_wit_19 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_safety_wit_19
  left
  intro initial_a updates positions_data values_data size input m positions values out xs xs_2 completed pr su ct ln PP SP CP LP i all b p v ans a __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hpow:=power_bound b (by omega)
  have hshift:Z.shiftl 1 b=Z.pow 2 b:=shift_one b (by omega)
  have hcast:signed_last_nbits (Z.pow 2 b) 32=Z.pow 2 b:=(Int_signed_eq _ (by change -2147483648≤_ ∧ _≤2147483647;omega)).symm
  have hshiftcast:signed_last_nbits (Z.shiftl 1 b) 32=Z.pow 2 b:=by rw[hshift,hcast]
  have hlength:Zlength (replace_Znth p v xs_2)=size:=by rw[Zlength_replace_Znth];assumption
  have hc:=root_count size b (replace_Znth p v xs_2) pr su ct ln hlength (by omega) H26
  have hw:=tree_weighted_bound size (b+1) (replace_Znth p v xs_2) pr su ct ln (by omega) hlength (by omega) H26 H27
  have hstep:ans+Znth (b*4*size+1) ct 0*signed_last_nbits (Z.shiftl 1 b) 32=P073Weighted (replace_Znth p v xs_2) (b+1):=by
    rw[weighted_step _ b (by omega),hc,hshiftcast,H29]
  have hpositive:0≤Znth (b*4*size+1) ct 0:=(H27.1 (b*4*size+1) (by constructor <;> nlinarith)).2.2.1
  have hprod:0≤Znth (b*4*size+1) ct 0*signed_last_nbits (Z.shiftl 1 b) 32:=by rw[hshiftcast];exact mul_nonneg hpositive hpow.1
  have hp0 : ((signed_last_nbits ((1 * (Z.pow (2) (b)))) (32)) <= INT_MAX) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : ((INT_MIN) <= (signed_last_nbits ((1 * (Z.pow (2) (b)))) (32))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (b <= 31) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : ((0 : Int) <= b) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  rw [Int.one_mul, hcast, ← hshift] at hp0 hp1
  exact ⟨hp0, hp1, (show (0 : Int) ≤ 1 by decide), hp2, hp3⟩


theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_1
  left
  intro initial_a updates positions_data values_data size input m positions values out __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hinput:∀k,0≤k ∧ k<size→0≤Znth k initial_a 0 ∧ Znth k initial_a 0≤100000:=by
    intro k hk;exact H5 k (by omega)
  have hupdates:∀k,0≤k ∧ k<m→((((0≤(Znth k updates __default).1 ∧ (Znth k updates __default).1<size) ∧ 0≤(Znth k updates __default).2) ∧ (Znth k updates __default).2≤100000) ∧ (Znth k updates __default).1=Znth k positions_data 0) ∧ (Znth k updates __default).2=Znth k values_data 0:=by
    intro k hk;have hb:=H6 k (by omega);have he:=H11 k hk
    exact ⟨⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,he.1⟩,he.2⟩
  have hsp:
    (naive_C_Rules.IntArray.full input size initial_a)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.undef_full out m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |->_)
  ** ((( &( "suff" ) )) # Ptr |->_)
  ** ((( &( "cnt" ) )) # Ptr |->_)
  ** ((( &( "len" ) )) # Ptr |->_)
    |-- (naive_C_Rules.IntArray.full input size (initial_a))
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.undef_full out m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |->_)
  ** ((( &( "suff" ) )) # Ptr |->_)
  ** ((( &( "cnt" ) )) # Ptr |->_)
  ** ((( &( "len" ) )) # Ptr |->_) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : ((initial_a) = initial_a) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (1 <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (size <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (1 <= m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (m <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (((@Zlength Int) ((initial_a))) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (((@Zlength (Int × Int)) (updates)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (((@Zlength Int) (positions_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Zlength Int) (values_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < size)) -> (((0 : Int) <= (Znth k (initial_a) (0 : Int))) ∧ ((Znth k (initial_a) (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k updates __default)))) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) < size)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth k updates __default))))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) <= 100000)) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) = (Znth k positions_data (0 : Int)))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) = (Znth k values_data (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨initial_a,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hsp heap hh⟩


theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_2
  left
  intro initial_a updates positions_data values_data size input m positions values out original retval __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hsp:
    (naive_C_Rules.IntArray.undef_full retval size)
  ** (naive_C_Rules.IntArray.full input size original)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.undef_full out m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |->_)
  ** ((( &( "suff" ) )) # Ptr |->_)
  ** ((( &( "cnt" ) )) # Ptr |->_)
  ** ((( &( "len" ) )) # Ptr |->_)
    |-- (naive_C_Rules.IntArray.full input size original)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.undef_full out m)
  ** (naive_C_Rules.IntArray.seg retval (0 : Int) (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (original)))
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) size)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |->_)
  ** ((( &( "suff" ) )) # Ptr |->_)
  ** ((( &( "cnt" ) )) # Ptr |->_)
  ** ((( &( "len" ) )) # Ptr |->_) := by
    try simp only[hreadL,hreadR]
    have hs:sublist 0 0 original=[]:=by rfl
    rw[hs]
    sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg retval size)
    cancel
    exact fun state h=>(naive_C_Rules.IntArray.seg_empty retval 0 0).2 state ⟨rfl,h⟩
  have hp0 : (original = initial_a) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (1 <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (size <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (1 <= m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (m <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((0 : Int) <= (0 : Int)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((0 : Int) <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (((@Zlength Int) (original)) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Zlength (Int × Int)) (updates)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Zlength Int) (positions_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (((@Zlength Int) (values_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < size)) -> (((0 : Int) <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k updates __default)))) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) < size)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth k updates __default))))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) <= 100000)) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) = (Znth k positions_data (0 : Int)))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) = (Znth k values_data (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp heap hh⟩


theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_3
  left
  intro initial_a updates positions_data values_data size input m positions values out original i a __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have happ:sublist 0 i original++[Znth i original 0]=sublist 0 (i+1) original:=by
    rw[sublist_split 0 (i+1) i original (by omega) (by omega),sublist_single 0 i original (by omega)]
  have hsp:
    (naive_C_Rules.IntArray.seg a (0 : Int) (i + 1) (((@sublist Int) ((0 : Int)) (i) (original)) ++ ((Znth i original (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg a (i + 1) size)
  ** (naive_C_Rules.IntArray.full input size original)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.undef_full out m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |->_)
  ** ((( &( "suff" ) )) # Ptr |->_)
  ** ((( &( "cnt" ) )) # Ptr |->_)
  ** ((( &( "len" ) )) # Ptr |->_)
    |-- (naive_C_Rules.IntArray.full input size original)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.undef_full out m)
  ** (naive_C_Rules.IntArray.seg a (0 : Int) (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (original)))
  ** (naive_C_Rules.IntArray.undef_seg a (i + 1) size)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |->_)
  ** ((( &( "suff" ) )) # Ptr |->_)
  ** ((( &( "cnt" ) )) # Ptr |->_)
  ** ((( &( "len" ) )) # Ptr |->_) := by
    try simp only[hreadL,hreadR]
    rw[←happ]
    cancel
  have hp0 : (original = initial_a) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (1 <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (size <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (1 <= m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (m <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((0 : Int) <= (i + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((i + 1) <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (((@Zlength Int) (original)) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Zlength (Int × Int)) (updates)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Zlength Int) (positions_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (((@Zlength Int) (values_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < size)) -> (((0 : Int) <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k updates __default)))) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) < size)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth k updates __default))))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) <= 100000)) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) = (Znth k positions_data (0 : Int)))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) = (Znth k values_data (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp heap hh⟩


theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_4
  left
  intro initial_a updates positions_data values_data size input m positions values out original i a __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have he:i=size:=by omega
  have hf:sublist 0 i original=original:=sublist_self original i (by omega)
  have hsp:
    (naive_C_Rules.IntArray.full input size original)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.undef_full out m)
  ** (naive_C_Rules.IntArray.seg a (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (original)))
  ** (naive_C_Rules.IntArray.undef_seg a i size)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |->_)
  ** ((( &( "suff" ) )) # Ptr |->_)
  ** ((( &( "cnt" ) )) # Ptr |->_)
  ** ((( &( "len" ) )) # Ptr |->_)
    |-- (naive_C_Rules.IntArray.full input size original)
  ** (naive_C_Rules.IntArray.full a size original)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.undef_full out m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |->_)
  ** ((( &( "suff" ) )) # Ptr |->_)
  ** ((( &( "cnt" ) )) # Ptr |->_)
  ** ((( &( "len" ) )) # Ptr |->_) := by
    try simp only[hreadL,hreadR]
    rw[hf,he]
    sep_apply (naive_C_Rules.IntArray.seg_to_full a 0 size original)
    norm_num only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    cancel
    exact fun state h=>(naive_C_Rules.IntArray.undef_seg_empty a size).1 state h
  have hp0 : (original = initial_a) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (1 <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (size <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (1 <= m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (m <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (((@Zlength Int) (original)) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (((@Zlength (Int × Int)) (updates)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (((@Zlength Int) (positions_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Zlength Int) (values_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < size)) -> (((0 : Int) <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k updates __default)))) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) < size)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth k updates __default))))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) <= 100000)) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) = (Znth k positions_data (0 : Int)))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) = (Znth k values_data (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hsp heap hh⟩


theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_5
  left
  intro initial_a updates positions_data values_data size input m positions values out original a retval retval_2 retval_3 retval_4 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hlay:=root_layout size (by omega)
  obtain ⟨hz,hbuf⟩:=zero_buffers size 1 0 size (by omega)
  have hsp:
    (naive_C_Rules.IntArray.full retval_4 (4 * size) ((@repeat_Z Int) ((0 : Int)) ((4 * size))))
  ** (naive_C_Rules.Int64Array.full retval_3 ((17 * 4) * size) ((@repeat_Z Int) ((0 : Int)) (((17 * 4) * size))))
  ** (naive_C_Rules.IntArray.full retval_2 ((17 * 4) * size) ((@repeat_Z Int) ((0 : Int)) (((17 * 4) * size))))
  ** (naive_C_Rules.IntArray.full retval ((17 * 4) * size) ((@repeat_Z Int) ((0 : Int)) (((17 * 4) * size))))
  ** (naive_C_Rules.IntArray.full input size original)
  ** (naive_C_Rules.IntArray.full a size original)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.undef_full out m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> (retval))
  ** ((( &( "suff" ) )) # Ptr |-> (retval_2))
  ** ((( &( "cnt" ) )) # Ptr |-> (retval_3))
  ** ((( &( "len" ) )) # Ptr |-> (retval_4))
    |-- (naive_C_Rules.IntArray.full input size original)
  ** (naive_C_Rules.IntArray.full a size original)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.undef_full out m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> ((retval)))
  ** ((( &( "suff" ) )) # Ptr |-> ((retval_2)))
  ** ((( &( "cnt" ) )) # Ptr |-> ((retval_3)))
  ** ((( &( "len" ) )) # Ptr |-> ((retval_4)))
  ** (naive_C_Rules.IntArray.full (retval) (68 * size) ((@repeat_Z Int) ((0 : Int)) ((68 * size))))
  ** (naive_C_Rules.IntArray.full (retval_2) (68 * size) ((@repeat_Z Int) ((0 : Int)) ((68 * size))))
  ** (naive_C_Rules.Int64Array.full (retval_3) (68 * size) ((@repeat_Z Int) ((0 : Int)) ((68 * size))))
  ** (naive_C_Rules.IntArray.full (retval_4) (4 * size) ((@repeat_Z Int) ((0 : Int)) ((4 * size)))) := by
    try simp only[hreadL,hreadR]
    norm_num only[Int.mul_assoc]
    cancel
  have hp0 : (original = initial_a) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (1 <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (size <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (1 <= m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (m <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : (((17 * 4) * size) = (68 * size)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (((@Zlength Int) (original)) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (((@Zlength (Int × Int)) (updates)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Zlength Int) (positions_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Zlength Int) (values_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < size)) -> (((0 : Int) <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k updates __default)))) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) < size)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth k updates __default))))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) <= 100000)) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) = (Znth k positions_data (0 : Int)))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) = (Znth k values_data (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (P073Layout size 1 (0 : Int) size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (P073ZeroTree size 1 (0 : Int) size ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((4 * size)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (P073BufferBounds size ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((4 * size)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨retval,retval_2,retval_3,retval_4,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp heap hh⟩


theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_6
  left
  intro initial_a updates positions_data values_data size input m positions values out xs PP SP CP LP all a pr1 su1 ct1 ln1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hh0:=history_init xs updates
  have hsp:
    ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full a size xs)
  ** (naive_C_Rules.IntArray.full PP (68 * size) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * size) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * size) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * size) ln1)
  ** (naive_C_Rules.IntArray.full input size xs)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.undef_full out m)
    |-- (naive_C_Rules.IntArray.full input size xs)
  ** (naive_C_Rules.IntArray.full a size (xs))
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) (0 : Int) (([]:List Int)))
  ** (naive_C_Rules.Int64Array.undef_seg out (0 : Int) m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> ((PP)))
  ** ((( &( "suff" ) )) # Ptr |-> ((SP)))
  ** ((( &( "cnt" ) )) # Ptr |-> ((CP)))
  ** ((( &( "len" ) )) # Ptr |-> ((LP)))
  ** (naive_C_Rules.IntArray.full (PP) (68 * size) (pr1))
  ** (naive_C_Rules.IntArray.full (SP) (68 * size) (su1))
  ** (naive_C_Rules.Int64Array.full (CP) (68 * size) (ct1))
  ** (naive_C_Rules.IntArray.full (LP) (4 * size) (ln1)) := by
    try simp only[hreadL,hreadR]
    sep_apply (naive_C_Rules.Int64Array.undef_full_to_undef_seg out m)
    cancel
    exact fun state h=>(naive_C_Rules.Int64Array.seg_empty out 0 0).2 state ⟨rfl,h⟩
  have hp0 : (xs = initial_a) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (1 <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (size <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (1 <= m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (m <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((0 : Int) <= (0 : Int)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((0 : Int) <= m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (all = (68 * size)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Zlength Int) (xs)) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Zlength Int) ((xs))) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (((@Zlength (Int × Int)) (updates)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (((@Zlength Int) (positions_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (((@Zlength Int) (values_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < size)) -> (((0 : Int) <= (Znth k (xs) (0 : Int))) ∧ ((Znth k (xs) (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k updates __default)))) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) < size)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth k updates __default))))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) <= 100000)) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) = (Znth k positions_data (0 : Int)))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) = (Znth k values_data (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073Layout size 1 (0 : Int) size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073Tree size 1 (0 : Int) size (xs) (pr1) (su1) (ct1) (ln1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp17 : (P073BufferBounds size (pr1) (su1) (ct1) (ln1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp18 : (P073History xs updates (0 : Int) (xs) (([]:List Int))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨xs,pr1,su1,ct1,ln1,PP,SP,CP,LP,([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩


theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_7
  left
  intro initial_a updates positions_data values_data size input m positions values out xs xs_2 completed pr su ct ln PP SP CP LP i all a pr1 su1 ct1 __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hu:=H19 i (by omega)
  have hw:P073Weighted (replace_Znth (Znth i positions_data 0) (Znth i values_data 0) xs_2) 0=0:=range_empty _ _ _ (by omega)
  have hsp:
    ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * size) pr1)
  ** (naive_C_Rules.IntArray.full SP (68 * size) su1)
  ** (naive_C_Rules.Int64Array.full CP (68 * size) ct1)
  ** (naive_C_Rules.IntArray.full LP (4 * size) ln)
  ** (naive_C_Rules.IntArray.full a size ((@replace_Znth Int) ((Znth i positions_data (0 : Int))) ((Znth i values_data (0 : Int))) (xs_2)))
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full input size xs)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i completed)
  ** (naive_C_Rules.Int64Array.undef_seg out i m)
    |-- (naive_C_Rules.IntArray.full input size xs)
  ** (naive_C_Rules.IntArray.full a size ((@replace_Znth Int) ((Znth i positions_data (0 : Int))) ((Znth i values_data (0 : Int))) (xs_2)))
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i completed)
  ** (naive_C_Rules.Int64Array.undef_seg out i m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> ((PP)))
  ** ((( &( "suff" ) )) # Ptr |-> ((SP)))
  ** ((( &( "cnt" ) )) # Ptr |-> ((CP)))
  ** ((( &( "len" ) )) # Ptr |-> ((LP)))
  ** (naive_C_Rules.IntArray.full (PP) (68 * size) (pr1))
  ** (naive_C_Rules.IntArray.full (SP) (68 * size) (su1))
  ** (naive_C_Rules.Int64Array.full (CP) (68 * size) (ct1))
  ** (naive_C_Rules.IntArray.full (LP) (4 * size) (ln)) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (xs = initial_a) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (1 <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (size <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (1 <= m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (m <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((0 : Int) <= i) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (i < m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (all = (68 * size)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((0 : Int) <= (0 : Int)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : ((0 : Int) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : ((0 : Int) <= (Znth i positions_data (0 : Int))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : ((Znth i positions_data (0 : Int)) < size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : ((0 : Int) <= (Znth i values_data (0 : Int))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : ((Znth i values_data (0 : Int)) <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : ((Znth i positions_data (0 : Int)) = (Znth i positions_data (0 : Int))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : ((Znth i values_data (0 : Int)) = (Znth i values_data (0 : Int))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (((@Zlength Int) (xs)) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp17 : (((@Zlength Int) (xs_2)) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp18 : (((@Zlength (Int × Int)) (updates)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp19 : (((@Zlength Int) (positions_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp20 : (((@Zlength Int) (values_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < size)) -> (((0 : Int) <= (Znth k xs_2 (0 : Int))) ∧ ((Znth k xs_2 (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k updates __default)))) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) < size)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth k updates __default))))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) <= 100000)) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) = (Znth k positions_data (0 : Int)))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) = (Znth k values_data (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp23 : (P073Layout size 1 (0 : Int) size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp24 : (P073Tree size 1 (0 : Int) size ((@replace_Znth Int) ((Znth i positions_data (0 : Int))) ((Znth i values_data (0 : Int))) (xs_2)) (pr1) (su1) (ct1) (ln)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp25 : (P073BufferBounds size (pr1) (su1) (ct1) (ln)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp26 : (P073History xs updates i xs_2 completed) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp27 : ((0 : Int) = (P073Weighted (((@replace_Znth Int) ((Znth i positions_data (0 : Int))) ((Znth i values_data (0 : Int))) (xs_2))) ((0 : Int)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp28 : ((0 : Int) <= (0 : Int)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp29 : ((0 : Int) <= 655361553550000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp30 : (((0 : Int) < 17) -> (((0 : Int) <= ((((0 : Int) * 4) * size) + 1)) ∧ (((((0 : Int) * 4) * size) + 1) < (68 * size)))) := by
    intro hlt;exact packed_bounds size (0) 1 (by omega) (by omega) (by omega)
  exact ⟨pr1,su1,ct1,ln,PP,SP,CP,LP,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp heap hh⟩


theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_8
  left
  intro initial_a updates positions_data values_data size input m positions values out xs xs_2 completed pr su ct ln PP SP CP LP i all b p v ans a __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hpow:=power_bound b (by omega)
  have hshift:Z.shiftl 1 b=Z.pow 2 b:=shift_one b (by omega)
  have hcast:signed_last_nbits (Z.pow 2 b) 32=Z.pow 2 b:=(Int_signed_eq _ (by change -2147483648≤_ ∧ _≤2147483647;omega)).symm
  have hshiftcast:signed_last_nbits (Z.shiftl 1 b) 32=Z.pow 2 b:=by rw[hshift,hcast]
  have hlength:Zlength (replace_Znth p v xs_2)=size:=by rw[Zlength_replace_Znth];assumption
  have hc:=root_count size b (replace_Znth p v xs_2) pr su ct ln hlength (by omega) H26
  have hw:=tree_weighted_bound size (b+1) (replace_Znth p v xs_2) pr su ct ln (by omega) hlength (by omega) H26 H27
  have hstep:ans+Znth (b*4*size+1) ct 0*signed_last_nbits (Z.shiftl 1 b) 32=P073Weighted (replace_Znth p v xs_2) (b+1):=by
    rw[weighted_step _ b (by omega),hc,hshiftcast,H29]
  have hpositive:0≤Znth (b*4*size+1) ct 0:=(H27.1 (b*4*size+1) (by constructor <;> nlinarith)).2.2.1
  have hprod:0≤Znth (b*4*size+1) ct 0*signed_last_nbits (Z.shiftl 1 b) 32:=by rw[hshiftcast];exact mul_nonneg hpositive hpow.1
  have hsp:
    (naive_C_Rules.Int64Array.full CP (68 * size) ct)
  ** (naive_C_Rules.IntArray.full input size xs)
  ** (naive_C_Rules.IntArray.full a size ((@replace_Znth Int) (p) (v) (xs_2)))
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i completed)
  ** (naive_C_Rules.Int64Array.undef_seg out i m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * size) pr)
  ** (naive_C_Rules.IntArray.full SP (68 * size) su)
  ** (naive_C_Rules.IntArray.full LP (4 * size) ln)
    |-- (naive_C_Rules.IntArray.full input size xs)
  ** (naive_C_Rules.IntArray.full a size ((@replace_Znth Int) (p) (v) (xs_2)))
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i completed)
  ** (naive_C_Rules.Int64Array.undef_seg out i m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> ((PP)))
  ** ((( &( "suff" ) )) # Ptr |-> ((SP)))
  ** ((( &( "cnt" ) )) # Ptr |-> ((CP)))
  ** ((( &( "len" ) )) # Ptr |-> ((LP)))
  ** (naive_C_Rules.IntArray.full (PP) (68 * size) (pr))
  ** (naive_C_Rules.IntArray.full (SP) (68 * size) (su))
  ** (naive_C_Rules.Int64Array.full (CP) (68 * size) (ct))
  ** (naive_C_Rules.IntArray.full (LP) (4 * size) (ln)) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (xs = initial_a) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (1 <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (size <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (1 <= m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (m <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((0 : Int) <= i) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (i < m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (all = (68 * size)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : ((0 : Int) <= (b + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : ((b + 1) <= 17) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : ((0 : Int) <= p) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (p < size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : ((0 : Int) <= v) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : (v <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : (p = (Znth i positions_data (0 : Int))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (v = (Znth i values_data (0 : Int))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (((@Zlength Int) (xs)) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp17 : (((@Zlength Int) (xs_2)) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp18 : (((@Zlength (Int × Int)) (updates)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp19 : (((@Zlength Int) (positions_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp20 : (((@Zlength Int) (values_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < size)) -> (((0 : Int) <= (Znth k xs_2 (0 : Int))) ∧ ((Znth k xs_2 (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k updates __default)))) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) < size)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth k updates __default))))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) <= 100000)) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) = (Znth k positions_data (0 : Int)))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) = (Znth k values_data (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp23 : (P073Layout size 1 (0 : Int) size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp24 : (P073Tree size 1 (0 : Int) size ((@replace_Znth Int) (p) (v) (xs_2)) (pr) (su) (ct) (ln)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp25 : (P073BufferBounds size (pr) (su) (ct) (ln)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp26 : (P073History xs updates i xs_2 completed) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp27 : ((ans + ((Znth (((b * 4) * size) + 1) ct (0 : Int)) * (signed_last_nbits ((Z.shiftl 1 b)) (32)))) = (P073Weighted (((@replace_Znth Int) (p) (v) (xs_2))) ((b + 1)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp28 : ((0 : Int) <= (ans + ((Znth (((b * 4) * size) + 1) ct (0 : Int)) * (signed_last_nbits ((Z.shiftl 1 b)) (32))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp29 : ((ans + ((Znth (((b * 4) * size) + 1) ct (0 : Int)) * (signed_last_nbits ((Z.shiftl 1 b)) (32)))) <= 655361553550000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp30 : (((b + 1) < 17) -> (((0 : Int) <= ((((b + 1) * 4) * size) + 1)) ∧ (((((b + 1) * 4) * size) + 1) < (68 * size)))) := by
    intro hlt;exact packed_bounds size (b+1) 1 (by omega) (by omega) (by omega)
  rw [hshiftcast, ← hshift] at hp27 hp28 hp29
  exact ⟨pr,su,ct,ln,PP,SP,CP,LP,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hp28,hp29,hp30,hsp heap hh⟩


theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_entail_wit_9
  left
  intro initial_a updates positions_data values_data size input m positions values out xs xs_2 completed pr su ct ln PP SP CP LP i all b p v ans a __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hu:=H24 i (by omega)
  have hread:Znth i updates (0,0)=Znth i updates __default:=Znth_indep updates i (0,0) __default (by omega)
  have hupdate:ApplyPointUpdate xs_2 (Znth i updates (0,0))=replace_Znth p v xs_2:=by
    unfold ApplyPointUpdate;rw[hread];congr 1 <;> omega
  have hbounds:=replace_preserves_bounds xs_2 p v (by omega) (by omega) (by intro k hk;exact H23 k (by omega))
  have he:ans=AndExerciseSum (ApplyPointUpdate xs_2 (Znth i updates (0,0))):=by
    rw[hupdate,←weighted_spec_indexed _ hbounds,←show b=17 by omega];exact H29
  have hhist:=history_snoc xs xs_2 completed updates i ans (by omega) H28 he
  rw[hupdate] at hhist
  have hlen:Zlength (replace_Znth p v xs_2)=size:=by rw[Zlength_replace_Znth];assumption
  have hbnds:∀k,0≤k ∧ k<size→0≤Znth k (replace_Znth p v xs_2) 0 ∧ Znth k (replace_Znth p v xs_2) 0≤100000:=by
    intro k hk;exact hbounds k (by omega)
  have hsp:
    (naive_C_Rules.Int64Array.seg out (0 : Int) (i + 1) (completed ++ (ans :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg out (i + 1) m)
  ** (naive_C_Rules.IntArray.full input size xs)
  ** (naive_C_Rules.IntArray.full a size ((@replace_Znth Int) (p) (v) (xs_2)))
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> (PP))
  ** ((( &( "suff" ) )) # Ptr |-> (SP))
  ** ((( &( "cnt" ) )) # Ptr |-> (CP))
  ** ((( &( "len" ) )) # Ptr |-> (LP))
  ** (naive_C_Rules.IntArray.full PP (68 * size) pr)
  ** (naive_C_Rules.IntArray.full SP (68 * size) su)
  ** (naive_C_Rules.Int64Array.full CP (68 * size) ct)
  ** (naive_C_Rules.IntArray.full LP (4 * size) ln)
    |-- (naive_C_Rules.IntArray.full input size xs)
  ** (naive_C_Rules.IntArray.full a size (replace_Znth p v xs_2))
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) (i + 1) (completed++[ans]))
  ** (naive_C_Rules.Int64Array.undef_seg out (i + 1) m)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> ((PP)))
  ** ((( &( "suff" ) )) # Ptr |-> ((SP)))
  ** ((( &( "cnt" ) )) # Ptr |-> ((CP)))
  ** ((( &( "len" ) )) # Ptr |-> ((LP)))
  ** (naive_C_Rules.IntArray.full (PP) (68 * size) (pr))
  ** (naive_C_Rules.IntArray.full (SP) (68 * size) (su))
  ** (naive_C_Rules.Int64Array.full (CP) (68 * size) (ct))
  ** (naive_C_Rules.IntArray.full (LP) (4 * size) (ln)) := by
    try simp only[hreadL,hreadR]
    cancel
  have hp0 : (xs = initial_a) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (1 <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (size <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (1 <= m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : (m <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((0 : Int) <= (i + 1)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : ((i + 1) <= m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (all = (68 * size)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : (((@Zlength Int) (xs)) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (((@Zlength Int) ((replace_Znth p v xs_2))) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (((@Zlength (Int × Int)) (updates)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (((@Zlength Int) (positions_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (((@Zlength Int) (values_data)) = m) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < size)) -> (((0 : Int) <= (Znth k (replace_Znth p v xs_2) (0 : Int))) ∧ ((Znth k (replace_Znth p v xs_2) (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k updates __default)))) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) < size)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth k updates __default))))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) <= 100000)) ∧ (((@Prod.fst Int Int) ((Znth k updates __default))) = (Znth k positions_data (0 : Int)))) ∧ (((@Prod.snd Int Int) ((Znth k updates __default))) = (Znth k values_data (0 : Int))))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp15 : (P073Layout size 1 (0 : Int) size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp16 : (P073Tree size 1 (0 : Int) size (replace_Znth p v xs_2) (pr) (su) (ct) (ln)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp17 : (P073BufferBounds size (pr) (su) (ct) (ln)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp18 : (P073History xs updates (i + 1) (replace_Znth p v xs_2) (completed++[ans])) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨replace_Znth p v xs_2,pr,su,ct,ln,PP,SP,CP,LP,completed++[ans],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩


theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_return_wit_1
  left
  intro initial_a updates positions_data values_data size input m positions values out xs contents contents_2 contents_3 contents_4 contents_5 result i all __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro heap hh
  have hi:i=m:=by omega
  have hhist:P073History initial_a updates (Zlength updates) contents result:=by rw[←H2,H12,←hi];exact H20
  have hspec:=history_finish initial_a contents result updates hhist
  have hsp:
    (naive_C_Rules.IntArray.full input size xs)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.seg out (0 : Int) i result)
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "suff" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "cnt" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Ptr |-> ((0 : Int)))
    |-- (naive_C_Rules.IntArray.full input size initial_a)
  ** (naive_C_Rules.IntArray.full positions m positions_data)
  ** (naive_C_Rules.IntArray.full values m values_data)
  ** (naive_C_Rules.Int64Array.full out m (result))
  ** ((( &( "n" ) )) # Int |-> (size))
  ** ((( &( "pref" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "suff" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "cnt" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Ptr |-> ((0 : Int))) := by
    try simp only[hreadL,hreadR]
    rw[H2,hi]
    sep_apply (naive_C_Rules.Int64Array.seg_to_full out 0 m result)
    norm_num only[Int.zero_mul,Int.add_zero,Int.sub_zero]
    cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_lib.Spec  initial_a updates (result)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  exact ⟨result,hp0,hsp heap hh⟩


theorem proof_of_solver_partial_solve_wit_8_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_partial_solve_wit_8_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_goal.solver_partial_solve_wit_8_pure
  left
  intro initial_a updates positions_data values_data size input m positions values out original PP SP CP LP all a __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro heap hh
  have hlen:Zlength (repeat_Z (0:Int) (4*size))=4*size:=by change ((List.replicate (4*size).toNat (0:Int)).length:Int)=4*size;rw[List.length_replicate,Int.toNat_of_nonneg (by omega)]
  have hp0 : (1 <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp1 : (size <= 100000) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp2 : (1 <= 1) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp3 : (1 < (4 * size)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp4 : ((0 : Int) <= (0 : Int)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp5 : ((0 : Int) < size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp6 : (size <= size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp7 : (((@Zlength Int) (original)) = size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < size)) -> (((0 : Int) <= (Znth k original (0 : Int))) ∧ ((Znth k original (0 : Int)) <= 100000))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp9 : (P073Layout size 1 (0 : Int) size) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp10 : (P073ZeroTree size 1 (0 : Int) size ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((4 * size)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp11 : (P073BufferBounds size ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((68 * size))) ((@repeat_Z Int) ((0 : Int)) ((4 * size)))) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  have hp12 : (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) ((4 * size))))) = (4 * size)) := by
    try simp only[hquot,hmul]
    try simp only[Int.one_mul,hcast]
    try simp only[hreadL,hreadR]
    first | assumption | rfl | omega | (norm_num only[INT_MAX,INT_MIN,INT64_MAX,INT64_MIN]; omega) | nlinarith
  repeat' (first | assumption | apply And.intro)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_proof_manual
