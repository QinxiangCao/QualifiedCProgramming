import SimpleC.EE.LLM_bench.Engineering.string.strcat_goal
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic SimpleC.stdlib.string_lib
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private noncomputable abbrev charArray := naive_C_Rules.CharArray

private theorem char_full_single (p v : Int) :
    charArray.full p 1 [v] |-- p # Char |-> v := by
  rel_rw [charArray.full_unfold p 1 [] v, charArray.seg_empty p 1 1]
  entailer!

private theorem char_single_full (p v : Int) :
    p # Char |-> v |-- charArray.full p 1 [v] := by
  have h := charArray.seg_single p 0 v
  change ((p + 0 * 1) # Char |-> v) |-- charArray.seg p 0 1 [v] at h
  simp only [Int.zero_mul, Int.add_zero] at h
  sep_apply h
  sep_apply (charArray.seg_to_full p 0 1 [v])
  simp only [Int.zero_mul, Int.add_zero, Int.sub_zero]
  entailer!

private theorem char_full_snoc (p n : Int) (xs : List Int) (v : Int) (hn : 0 ≤ n) :
    charArray.full p n xs ** ((p + n * sizeof(CHAR)) # Char |-> v) |--
      charArray.full p (n+1) (xs ++ [v]) := by
  sep_apply (char_single_full (p+n*sizeof(CHAR)) v)
  have h := charArray.full_merge_to_full p n (n+1) xs [v] ⟨hn, by omega⟩
  simp only [show n+1-n = 1 by omega] at h
  change (charArray.full p n xs ** charArray.full (p+n*sizeof(CHAR)) 1 [v] |-- charArray.full p (n+1) (xs++[v])) at h
  sep_apply h
  entailer!

private theorem char_full_unsnoc (p : Int) (xs : List Int) :
    charArray.full p (Zlength xs+1) (xs ++ [0]) |--
      charArray.full p (Zlength xs) xs ** ((p+Zlength xs*sizeof(CHAR)) # Char |-> 0) := by
  have hz := Zlength_nonneg xs
  sep_apply (charArray.full_split_to_full p (Zlength xs) (Zlength xs+1) (xs++[0]) ⟨hz, by omega⟩)
  rw [sublist_app_exact1 xs [0], sublist_single 0 (Zlength xs) (xs++[0]) (by rw [Zlength_app, Zlength_cons, Zlength_nil]; omega)]
  rw [show Znth (Zlength xs) (xs++[0]) 0 = 0 from c_string_Znth_terminator xs 0]
  rw [show Zlength xs+1-Zlength xs = 1 by omega]
  change (charArray.full p (Zlength xs) xs ** charArray.full (p+Zlength xs*sizeof(CHAR)) 1 [0] |-- _)
  sep_apply (char_full_single (p+Zlength xs*sizeof(CHAR)) 0)
  entailer!

private theorem char_missing_terminator (p : Int) (xs : List Int) :
    charArray.missing_i p (Zlength xs) 0 (Zlength xs+1) (xs++[0]) |--
      charArray.full p (Zlength xs) xs := by
  have h := charArray.missing_i_to_seg_tail p 0 (Zlength xs+1) 0 xs
  rw [show Zlength xs+1-1 = Zlength xs by omega] at h
  sep_apply h
  sep_apply (charArray.seg_to_full p 0 (Zlength xs) xs)
  simp only [Int.zero_mul, Int.add_zero, Int.sub_zero]
  entailer!

private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem char_context_eq : proofRules.CharArray = naive_C_Rules.CharArray := rfl

private theorem prefix_length (xs : List Int) (i : Int)
    (hi : 0 ≤ i ∧ i ≤ string_length xs) : Zlength (sublist 0 i xs) = i := by
  unfold Zlength
  rw [sublist_length 0 i xs ⟨by omega, hi.1⟩ hi.2]
  simp only [Int.sub_zero]
  exact Int.toNat_of_nonneg hi.1

private theorem copied_prefix_succ (xs : List Int) (i : Int)
    (hlo : 0 ≤ i) (hhi : i < string_length xs) :
    sublist 0 i xs ++ [Znth i (c_string xs) 0] = sublist 0 (i+1) xs := by
  rw [c_string_Znth_inside xs i 0 ⟨hlo, hhi⟩,
    sublist_split 0 (i+1) i xs ⟨by omega, hlo⟩ ⟨by omega, by exact (by omega : i+1 ≤ string_length xs)⟩,
    sublist_single 0 i xs ⟨hlo, hhi⟩]

private theorem concat_step (dst src : List Int) (p j : Int)
    (hj : 0 ≤ j ∧ j < string_length src) :
    charArray.full p (string_length dst+j+1+1)
      (((dst ++ sublist 0 j src) ++ [Znth j (c_string src) 0]) ++ [0]) |--
      charArray.full p (string_length dst+(j+1)) (dst ++ sublist 0 (j+1) src) **
        ((p+(string_length dst+(j+1))*sizeof(CHAR)) # Char |-> 0) := by
  rw [List.append_assoc dst, copied_prefix_succ src j hj.1 hj.2]
  have hl : Zlength (dst ++ sublist 0 (j+1) src) = string_length dst+(j+1) := by
    rw [Zlength_app, prefix_length src (j+1) ⟨by omega, by omega⟩]
    rfl
  have he : string_length dst+j+1+1 = (string_length dst+(j+1))+1 := by omega
  rw [he, ← hl]
  exact char_full_unsnoc p (dst ++ sublist 0 (j+1) src)

theorem proof_of_strcat_safety_wit_3 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_safety_wit_3 := by
  right
  intro dst_str src_str dest src i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  have hd := string_length_nonneg dst_str
  have hs' := string_length_nonneg src_str
  constructor <;> change _ ≤ _ <;> norm_num only [INT_MIN, INT_MAX] at * <;> omega

theorem proof_of_strcat_safety_wit_8 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_safety_wit_8 := by
  right
  intro dst_str src_str dest src i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 state hs
  have hd := string_length_nonneg dst_str
  have hs' := string_length_nonneg src_str
  constructor <;> change _ ≤ _ <;> norm_num only [INT_MIN, INT_MAX] at * <;> omega

theorem proof_of_strcat_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_entail_wit_1 := by
  right
  intro dst_str src_str PreH1 PreH2 PreH3 state hs
  exact ⟨fun k hk => by omega, string_length_nonneg dst_str, hs.2⟩

theorem proof_of_strcat_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_entail_wit_2 := by
  right
  intro dst_str src_str i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  have hi := c_string_nonzero_index_lt dst_str i (by assumption) (by assumption) (by assumption)
  have hle : i+1 ≤ string_length dst_str := by omega
  refine ⟨?_, hle, hs.2⟩
  intro k hk
  have hk2 : 0 ≤ k ∧ k < string_length dst_str := by omega
  exact (by assumption : valid_string dst_str).2 k hk2

theorem proof_of_strcat_entail_wit_3 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_entail_wit_3
  right
  intro dst_str src_str dest i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
  have he := c_string_zero_index_eq_length dst_str i (by assumption) (by assumption) (by assumption) (by assumption)
  simp only [Int.add_zero, show sublist 0 0 src_str = [] from rfl, List.append_nil]
  intro state hs
  exact ⟨string_length_nonneg src_str, he, (c_string_Znth_terminator dst_str 0).symm,
    char_missing_terminator dest dst_str state hs⟩

theorem proof_of_strcat_entail_wit_4 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_entail_wit_4 := by
  right
  intro dst_str src_str i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  exact ⟨c_string_nonzero_index_lt src_str j (by assumption) (by assumption) (by assumption), hs.2⟩

theorem proof_of_strcat_entail_wit_5 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_entail_wit_5
  right
  intro dst_str src_str dest i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  exact concat_step dst_str src_str dest j ⟨by assumption, by assumption⟩

theorem proof_of_strcat_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_return_wit_1
  simp only [char_context_eq]
  right
  intro dst_str src_str dest i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
  have he := c_string_zero_index_eq_length src_str j (by assumption) (by assumption) (by assumption) (by assumption)
  subst j
  rw [sublist_self src_str (string_length src_str) rfl]
  sep_apply (charArray.undef_seg_empty dest (string_length dst_str+string_length src_str+1)).1
  sep_apply (char_full_snoc dest (string_length dst_str+string_length src_str) (dst_str++src_str) 0 (by have := string_length_nonneg dst_str; have := string_length_nonneg src_str; omega))
  simp only [SimpleC.stdlib.string_lib.string_length, Zlength_app, SimpleC.stdlib.string_lib.c_string]
  entailer!

theorem proof_of_strncat_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_entail_wit_1 := by
  right
  intro dst_str src_str n PreH1 PreH2 PreH3 PreH4 PreH5 state hs
  exact ⟨fun k hk => by omega, string_length_nonneg dst_str, hs.2⟩

theorem proof_of_strncat_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_entail_wit_2 := by
  right
  intro dst_str src_str n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs
  have hi := c_string_nonzero_index_lt dst_str i (by assumption) (by assumption) (by assumption)
  have hle : i+1 ≤ string_length dst_str := by omega
  refine ⟨?_, hle, hs.2⟩
  intro k hk
  have hk2 : 0 ≤ k ∧ k < string_length dst_str := by omega
  exact (by assumption : valid_string dst_str).2 k hk2

theorem proof_of_strncat_entail_wit_3 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_entail_wit_3
  right
  intro dst_str src_str dest n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
  have he := c_string_zero_index_eq_length dst_str i (by assumption) (by assumption) (by assumption) (by assumption)
  simp only [Int.add_zero, show sublist 0 0 src_str = [] from rfl, List.append_nil]
  intro state hs
  exact ⟨string_length_nonneg src_str, he, (c_string_Znth_terminator dst_str 0).symm,
    char_missing_terminator dest dst_str state hs⟩

theorem proof_of_strncat_entail_wit_4 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_entail_wit_4
  right
  intro dst_str src_str dest n i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
  have hj := c_string_nonzero_index_lt src_str j (by assumption) (by assumption) (by assumption)
  have hle : j+1 ≤ string_length src_str := by omega
  intro state hs
  exact ⟨hle, concat_step dst_str src_str dest j ⟨by assumption, hj⟩ state hs⟩

theorem proof_of_strncat_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_return_wit_1
  simp only [char_context_eq]
  right
  intro dst_str src_str dest n i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  have he : j = n := by omega
  subst j
  let out := dst_str ++ sublist 0 n src_str
  have hl : string_length out = string_length dst_str+n := by
    change Zlength (dst_str ++ sublist 0 n src_str) = _
    rw [Zlength_app, prefix_length src_str n ⟨by assumption, by assumption⟩]
    rfl
  have hc : strncat_result dst_str src_str n out := by
    refine ⟨by assumption, ?_⟩
    by_cases hn : string_length src_str ≤ n
    · refine Or.inl ⟨hn, ?_⟩
      have heq : n = string_length src_str := by omega
      dsimp only [out]
      rw [heq, sublist_self src_str (string_length src_str) rfl]
    · exact Or.inr ⟨by omega, rfl⟩
  Exists out
  simp only [hl, SimpleC.stdlib.string_lib.c_string]
  sep_apply_right (charArray.undef_seg_empty dest (string_length dst_str+n+1)).2
  sep_apply (char_full_snoc dest (string_length dst_str+n) out 0 (by have := string_length_nonneg dst_str; omega))
  entailer!

theorem proof_of_strncat_return_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_return_wit_2
  simp only [char_context_eq]
  right
  intro dst_str src_str dest n i j PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
  have he := c_string_zero_index_eq_length src_str j (by assumption) (by assumption) (by assumption) (by assumption)
  subst j
  rw [sublist_self src_str (string_length src_str) rfl]
  have hc : strncat_result dst_str src_str n (dst_str++src_str) := ⟨by assumption, Or.inl ⟨by omega, rfl⟩⟩
  Exists (dst_str++src_str)
  simp only [SimpleC.stdlib.string_lib.string_length, Zlength_app, SimpleC.stdlib.string_lib.c_string]
  sep_apply (char_full_snoc dest (Zlength dst_str+Zlength src_str) (dst_str++src_str) 0 (by have := Zlength_nonneg dst_str; have := Zlength_nonneg src_str; omega))
  entailer!

theorem proof_of_strcat_safety_wit_7 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_safety_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_safety_wit_7
  intro dst_str src_str dest src i j _ _ hlen hi hj0 hj state hh
  have hdst := string_length_nonneg dst_str
  simp only [INT_MAX] at hlen
  exact ⟨(show i + j ≤ 2147483647 by omega), (show -2147483648 ≤ i + j by omega)⟩

theorem proof_of_strcat_safety_wit_10 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_safety_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_safety_wit_10
  intro dst_str src_str dest src i j _ _ hlen hi hj0 hj state hh
  have hdst := string_length_nonneg dst_str
  simp only [INT_MAX] at hlen
  exact ⟨(show i + (j + 1) ≤ 2147483647 by omega), (show -2147483648 ≤ i + (j + 1) by omega)⟩

theorem proof_of_strncat_safety_wit_10 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_safety_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strncat_safety_wit_10
  intro dst_str src_str dest src n i j _ hj _ _ _ _ hlen hi hj0 _ _ state hh
  have hdst := string_length_nonneg dst_str
  simp only [INT_MAX] at hlen
  exact ⟨(show i + (j + 1) ≤ 2147483647 by omega), (show -2147483648 ≤ i + (j + 1) by omega)⟩

theorem proof_of_strcat_safety_wit_11 : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_safety_wit_11 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.strcat_safety_wit_11
  intros
  intro state hh
  exact ⟨(show (0 : Int) ≤ 2147483647 by decide), (show -2147483648 ≤ (0 : Int) by decide)⟩

end SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual
