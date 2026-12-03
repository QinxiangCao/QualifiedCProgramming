import SimpleC.EE.LLM_bench.Engineering.string.memory_goal
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual
open AUXLib SimpleC.stdlib.string_lib

private theorem read_append_left (xs ys : List Int) (k : Int)
    (hk : 0 ≤ k ∧ k < Zlength xs) : Znth k (xs++ys) 0 = Znth k xs 0 := by
  change ListLib.Znth k (xs++ys) 0 = ListLib.Znth k xs 0
  apply ListLib.app_Znth1
  change 0 ≤ k ∧ k < Zlength xs
  exact hk

private theorem slice_length (xs : List Int) (lo hi : Int)
    (hlo : 0 ≤ lo) (hhi : lo ≤ hi) (hlen : hi ≤ Zlength xs) :
    Zlength (sublist lo hi xs) = hi-lo := by
  unfold Zlength
  rw [sublist_length lo hi xs ⟨hlo,hhi⟩ hlen]
  exact Int.toNat_of_nonneg (by omega)

private theorem move_length (xs : List Int) (s d n : Int)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (hsl : s+n ≤ Zlength xs) (hdl : d+n ≤ Zlength xs) :
    Zlength (memmove_content xs s d n) = Zlength xs := by
  unfold memmove_content
  rw [Zlength_app, Zlength_app,
    slice_length xs 0 d (by omega) hd (by omega),
    slice_length xs s (s+n) hs (by omega) hsl,
    slice_length xs (d+n) (Zlength xs) (by omega) hdl (by omega)]
  omega

private theorem move_zero (xs : List Int) (s d : Int)
    (hs : 0 ≤ s ∧ s ≤ Zlength xs) (hd : 0 ≤ d ∧ d ≤ Zlength xs) :
    memmove_content xs s d 0 = xs := by
  unfold memmove_content
  simp only [Int.add_zero]
  have hz : sublist s s xs = [] := by
    simp only [sublist, List.drop_take, Nat.sub_self, List.take_zero]
  rw [hz, List.append_nil, ← sublist_split 0 (Zlength xs) d xs ⟨by omega,hd.1⟩ ⟨hd.2,by omega⟩,
    sublist_self xs (Zlength xs) rfl]

private theorem move_nth (xs : List Int) (s d n k : Int)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (hsl : s+n ≤ Zlength xs) (hdl : d+n ≤ Zlength xs)
    (hk : 0 ≤ k ∧ k < Zlength xs) :
    Znth k (memmove_content xs s d n) 0 =
      if d ≤ k ∧ k < d+n then Znth (s+k-d) xs 0 else Znth k xs 0 := by
  have hl := slice_length xs 0 d (by omega) hd (by omega)
  have hm := slice_length xs s (s+n) hs (by omega) hsl
  simp only [Int.sub_zero] at hl
  have hm' : Zlength (sublist s (s+n) xs) = n := by omega
  unfold memmove_content
  rw [List.append_assoc]
  by_cases hbefore : k < d
  · rw [read_append_left (sublist 0 d xs) _ k ⟨hk.1,by omega⟩,
      Znth_sublist 0 0 k d xs (by omega) ⟨hk.1,by omega⟩,
      if_neg (by omega), Int.add_zero]
  · rw [app_Znth2 0 (sublist 0 d xs) _ k (by omega), hl]
    by_cases hinside : k < d+n
    · rw [read_append_left (sublist s (s+n) xs) _ (k-d) ⟨by omega,by omega⟩,
        Znth_sublist 0 s (k-d) (s+n) xs hs ⟨by omega,by omega⟩,
        if_pos ⟨by omega,hinside⟩]
      congr 1 <;> omega
    · rw [app_Znth2 0 (sublist s (s+n) xs) _ (k-d) (by omega), hm',
        Znth_sublist 0 (d+n) (k-d-n) (Zlength xs) xs (by omega) ⟨by omega,by omega⟩,
        if_neg (by omega)]
      congr 1 <;> omega

private theorem move_outside (xs : List Int) (s d n k : Int)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (hsl : s+n ≤ Zlength xs) (hdl : d+n ≤ Zlength xs)
    (hk : 0 ≤ k ∧ k < Zlength xs) (ho : k < d ∨ d+n ≤ k) :
    Znth k (memmove_content xs s d n) 0 = Znth k xs 0 := by
  rw [move_nth xs s d n k hs hd hn hsl hdl hk, if_neg (by omega)]

private theorem lists_eq_by_nth (xs ys : List Int) (hl : Zlength xs = Zlength ys)
    (hn : ∀ k, 0 ≤ k ∧ k < Zlength xs → Znth k xs 0 = Znth k ys 0) : xs = ys := by
  apply List.ext_getElem
  · change Int.ofNat xs.length = Int.ofNat ys.length at hl
    exact Int.ofNat.inj hl
  · intro k hx hy
    have he := hn k ⟨by omega, by exact Int.ofNat_lt.mpr hx⟩
    change xs.getD k 0 = ys.getD k 0 at he
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy, Option.getD_some] using he

private theorem move_forward (xs : List Int) (s d i : Int)
    (hds : 0 ≤ d ∧ d < s) (hi : 0 ≤ i)
    (hsl : s+i < Zlength xs) (hdl : d+i < Zlength xs) :
    replace_Znth (d+i) (Znth (s+i) (memmove_content xs s d i) 0)
      (memmove_content xs s d i) = memmove_content xs s d (i+1) := by
  have hl := move_length xs s d i (by omega) hds.1 hi (by omega) (by omega)
  have hl' := move_length xs s d (i+1) (by omega) hds.1 (by omega) (by omega) (by omega)
  rw [move_outside xs s d i (s+i) (by omega) hds.1 hi (by omega) (by omega) ⟨by omega,hsl⟩ (by omega)]
  apply lists_eq_by_nth
  · rw [Zlength_replace_Znth,hl,hl']
  · intro k hk
    rw [Zlength_replace_Znth,hl] at hk
    by_cases he : k = d+i
    · subst k
      rw [Znth_replace_Znth_Same 0 _ (d+i) _ ⟨by omega,by omega⟩,
        move_nth xs s d (i+1) (d+i) (by omega) hds.1 (by omega) (by omega) (by omega) ⟨by omega,hdl⟩,
        if_pos (by omega)]
      congr 1 <;> omega
    · rw [Znth_replace_Znth_Diff 0 _ (d+i) k _ ⟨by omega,by omega⟩ ⟨hk.1,by omega⟩ (Ne.symm he),
        move_nth xs s d i k (by omega) hds.1 hi (by omega) (by omega) hk,
        move_nth xs s d (i+1) k (by omega) hds.1 (by omega) (by omega) (by omega) hk]
      have hc : (d ≤ k ∧ k < d+i) ↔ (d ≤ k ∧ k < d+(i+1)) := by omega
      simp only [hc]

private theorem move_backward (xs : List Int) (s d n i : Int)
    (hsd : 0 ≤ s ∧ s ≤ d) (hi : 0 < i ∧ i ≤ n)
    (hsl : s+n ≤ Zlength xs) (hdl : d+n ≤ Zlength xs) :
    replace_Znth (d+(i-1))
      (Znth (s+(i-1)) (memmove_content xs (s+i) (d+i) (n-i)) 0)
      (memmove_content xs (s+i) (d+i) (n-i)) =
      memmove_content xs (s+(i-1)) (d+(i-1)) (n-(i-1)) := by
  have hl := move_length xs (s+i) (d+i) (n-i) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hl' := move_length xs (s+(i-1)) (d+(i-1)) (n-(i-1)) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [move_outside xs (s+i) (d+i) (n-i) (s+(i-1)) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨by omega,by omega⟩ (by omega)]
  apply lists_eq_by_nth
  · rw [Zlength_replace_Znth,hl,hl']
  · intro k hk
    rw [Zlength_replace_Znth,hl] at hk
    by_cases he : k = d+(i-1)
    · subst k
      rw [Znth_replace_Znth_Same 0 _ (d+(i-1)) _ ⟨by omega,by omega⟩,
        move_nth xs (s+(i-1)) (d+(i-1)) (n-(i-1)) (d+(i-1)) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨by omega,by omega⟩,
        if_pos (by omega)]
      congr 1 <;> omega
    · rw [Znth_replace_Znth_Diff 0 _ (d+(i-1)) k _ ⟨by omega,by omega⟩ ⟨hk.1,by omega⟩ (Ne.symm he),
        move_nth xs (s+i) (d+i) (n-i) k (by omega) (by omega) (by omega) (by omega) (by omega) hk,
        move_nth xs (s+(i-1)) (d+(i-1)) (n-(i-1)) k (by omega) (by omega) (by omega) (by omega) (by omega) hk]
      have hc : (d+i ≤ k ∧ k < d+i+(n-i)) ↔ (d+(i-1) ≤ k ∧ k < d+(i-1)+(n-(i-1))) := by omega
      simp only [hc]
      split <;> congr 1 <;> omega



open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic SimpleC.stdlib.string_lib
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private noncomputable abbrev charArray := naive_C_Rules.CharArray

private theorem char_full_single (p v : Int) :
    charArray.full p 1 [v] |-- p # Char |-> v := by
  sep_apply (charArray.full_to_seg p 1 [v])
  unfold SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg
  simp only [store_array_rec, Int.zero_mul, Int.add_zero]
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


private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem char_context_eq : proofRules.CharArray = naive_C_Rules.CharArray := rfl

private theorem buffer_view (base offset extent : Int) (xs : List Int) :
    charArray.seg (base+offset) (-offset) (extent-offset) xs =
      charArray.full base extent xs := by
  have h := charArray.seg_0_shift (base+offset) (-offset) (extent-offset) xs
  change naive_C_Rules.logic_equiv
    (charArray.seg (base+offset) (-offset) (extent-offset) xs)
    (charArray.seg (base+offset+(-offset)*1) 0 (extent-offset-(-offset)) xs) at h
  rw [show base+offset+(-offset)*1 = base by omega,
    show extent-offset-(-offset) = extent by omega] at h
  funext state
  apply propext
  exact ⟨h.1 state,h.2 state⟩

private theorem ascii_cast (xs : List Int) (k : Int)
    (ha : all_ascii xs) (hk : 0 ≤ k ∧ k < Zlength xs) :
    signed_last_nbits (Znth k xs 0) 8 = Znth k xs 0 := by
  apply signed_last_nbits_eq _ 8 (by decide)
  change -128 ≤ Znth k xs 0 ∧ Znth k xs 0 < 128
  have h := ha k hk
  omega

private theorem copy_prefix (xs : List Int) (i : Int) (hi : 0 ≤ i ∧ i < Zlength xs) :
    sublist 0 i xs ++ [Znth i xs 0] = sublist 0 (i+1) xs := by
  rw [sublist_split 0 (i+1) i xs ⟨by omega,hi.1⟩ ⟨by omega,by omega⟩,
    sublist_single 0 i xs hi]

private theorem empty_slice (xs : List Int) (i : Int) : sublist i i xs = [] := by
  simp only [sublist, List.drop_take, Nat.sub_self, List.take_zero]

private theorem suffix_prepend (p n i : Int) (xs : List Int)
    (hi : 0 ≤ i ∧ i < n) (hn : n = Zlength xs) :
    ((p+i*sizeof(CHAR)) # Char |-> Znth i xs 0) **
      charArray.full (p+(i+1)*sizeof(CHAR)) (n-(i+1)) (sublist (i+1) n xs) |--
      charArray.full (p+i*sizeof(CHAR)) (n-i) (sublist i n xs) := by
  rw [sublist_split i n (i+1) xs ⟨hi.1,by omega⟩ ⟨by omega,by omega⟩,
    sublist_single 0 i xs ⟨hi.1,by omega⟩]
  sep_apply (char_single_full (p+i*sizeof(CHAR)) (Znth i xs 0))
  have h := charArray.full_merge_to_full (p+i*sizeof(CHAR)) 1 (n-i) [Znth i xs 0] (sublist (i+1) n xs) ⟨by omega,by omega⟩
  change (charArray.full (p+i*sizeof(CHAR)) 1 [Znth i xs 0] **
    charArray.full (p+i*sizeof(CHAR)+1*1) (n-i-1) (sublist (i+1) n xs) |-- _) at h
  have hp : p+i*sizeof(CHAR)+1*1 = p+(i+1)*sizeof(CHAR) := by
    change p+i*1+1*1 = p+(i+1)*1
    omega
  rw [hp, show n-i-1 = n-(i+1) by omega] at h
  sep_apply h
  entailer!

theorem proof_of_memcpy_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memcpy_entail_wit_1 := by
  right
  intro bytes n PreH1 PreH2 PreH3 PreH4 state hs
  exact ⟨rfl,hs.2⟩

theorem proof_of_memcpy_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memcpy_entail_wit_2 := by
  right
  intro bytes n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  exact ⟨copy_prefix bytes i ⟨by assumption,by omega⟩,hs.2⟩

theorem proof_of_memcpy_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memcpy_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memcpy_return_wit_1
  simp only [char_context_eq]
  right
  intro bytes dest n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
  have he : i = n := by omega
  subst i
  rw [sublist_self bytes n (by omega)]
  intro state hs
  exact hs

theorem proof_of_memmove_entail_wit_1_1 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_1_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_1_1
  simp only [char_context_eq]
  right
  intro memory base source destination mode dest0 src0 n0 dest src n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  have hsrc : src0 = base+source := by omega
  rw [hsrc,buffer_view]
  rw [move_zero memory _ _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩]
  intro state hs
  exact hs

theorem proof_of_memmove_entail_wit_1_2 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_1_2 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_1_2
  simp only [char_context_eq]
  right
  intro bytes mode dest0 src0 n0 dest src n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
  subst dest src n
  sep_apply (charArray.undef_full_to_undef_seg dest0 n0)
  entailer!

theorem proof_of_memmove_entail_wit_2_1 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_2_1
  simp only [char_context_eq]
  right
  intro memory base source destination mode dest0 src0 n0 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [PreH12,PreH13,buffer_view]
  rw [show i-(-source) = source+i by omega]
  have he := move_outside memory source destination i (source+i) (by omega) (by assumption) (by assumption) (by omega) (by omega) ⟨by omega,by omega⟩ (by omega)
  intro state hs
  exact ⟨he,hs⟩

theorem proof_of_memmove_entail_wit_3_1 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_3_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_3_1
  simp only [char_context_eq]
  right
  intro memory base source destination mode dest0 src0 n0 i value PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [PreH11,PreH12,buffer_view]
  rw [PreH13, ascii_cast memory (source+i) (by assumption) ⟨by omega,by omega⟩,
    show i-(-destination) = destination+i by omega]
  have he := move_forward memory source destination i ⟨by assumption,by assumption⟩ (by assumption) (by omega) (by omega)
  rw [move_outside memory source destination i (source+i) (by omega) (by assumption) (by assumption) (by omega) (by omega) ⟨by omega,by omega⟩ (by omega)] at he
  rw [he]
  intro state hs
  exact hs

theorem proof_of_memmove_entail_wit_3_2 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_3_2 := by
  right
  intro bytes mode n0 i value PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
  rw [PreH8,ascii_cast bytes i PreH6 ⟨by assumption,by omega⟩]
  exact ⟨copy_prefix bytes i ⟨by assumption,by omega⟩,hs.2⟩

theorem proof_of_memmove_entail_wit_4_1 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_4_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_4_1
  simp only [char_context_eq]
  right
  intro memory base source destination mode dest0 src0 n0 dest src n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  have hsrc : src0 = base+source := by omega
  rw [hsrc,buffer_view]
  rw [show n0-n = 0 by omega]
  rw [move_zero memory _ _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩]
  intro state hs
  exact hs

theorem proof_of_memmove_entail_wit_4_2 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_4_2 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_4_2
  simp only [char_context_eq]
  right
  intro bytes mode dest0 src0 n0 dest src n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
  subst dest src n
  sep_apply (charArray.undef_full_to_undef_seg dest0 n0)
  entailer!
  exact empty_slice bytes n0

theorem proof_of_memmove_entail_wit_5_1 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_5_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_5_1
  simp only [char_context_eq]
  right
  intro memory base source destination mode dest0 src0 n0 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [PreH12,PreH13,buffer_view]
  rw [show i-1-(-source) = source+(i-1) by omega,show i-1+1 = i by omega]
  have he := move_outside memory (source+i) (destination+i) (n0-i) (source+(i-1)) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨by omega,by omega⟩ (by omega)
  intro state hs
  exact ⟨he,hs⟩

theorem proof_of_memmove_entail_wit_5_2 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_5_2 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_5_2
  simp only [char_context_eq]
  right
  intro bytes mode dest0 n0 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  rw [show i-1+1 = i by omega]
  intro state hs
  exact hs

theorem proof_of_memmove_entail_wit_6_1 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_6_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_6_1
  simp only [char_context_eq]
  right
  intro memory base source destination mode dest0 src0 n0 i value PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [PreH11,PreH12,buffer_view]
  rw [PreH13, ascii_cast memory (source+i) (by assumption) ⟨by omega,by omega⟩,
    show i-(-destination) = destination+i by omega]
  have he := move_backward memory source destination n0 (i+1) ⟨by assumption,by assumption⟩ ⟨by omega,by omega⟩ (by assumption) (by assumption)
  rw [show i+1-1 = i by omega,
    move_outside memory (source+(i+1)) (destination+(i+1)) (n0-(i+1)) (source+i) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨by omega,by omega⟩ (by omega)] at he
  rw [he]
  intro state hs
  exact hs

theorem proof_of_memmove_entail_wit_6_2 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_6_2 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_entail_wit_6_2
  simp only [char_context_eq]
  right
  intro bytes mode dest0 n0 i value PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  rw [PreH8,ascii_cast bytes i PreH6 ⟨by assumption,by omega⟩]
  exact suffix_prepend dest0 n0 i bytes ⟨by assumption,by assumption⟩ (by omega)

theorem proof_of_memmove_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_return_wit_1
  simp only [char_context_eq]
  right
  intro memory base source destination mode dest0 src0 n0 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  have he : i = n0 := by omega
  subst i
  rw [PreH12,buffer_view]
  intro state hs
  exact hs

theorem proof_of_memmove_return_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_return_wit_2
  simp only [char_context_eq]
  right
  intro bytes mode dest0 n0 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  have he : i = n0 := by omega
  subst i
  rw [sublist_self bytes n0 (by omega)]
  intro state hs
  exact hs

theorem proof_of_memmove_return_wit_3 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_return_wit_3
  simp only [char_context_eq]
  right
  intro memory base source destination mode dest0 src0 n0 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  have he : i = 0 := by omega
  subst i
  simp only [PreH12,buffer_view,Int.add_zero,Int.sub_zero]
  intro state hs
  exact hs

theorem proof_of_memmove_return_wit_4 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_return_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memmove_return_wit_4
  simp only [char_context_eq]
  right
  intro bytes mode dest0 n0 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  have he : i = 0 := by omega
  subst i
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  rw [sublist_self bytes n0 (by omega)]
  intro state hs
  exact hs

theorem proof_of_memset_entail_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memset_entail_wit_1 := by
  right
  intro c n PreH1 PreH2 PreH3 PreH4 state hs
  exact ⟨rfl,hs.2⟩

theorem proof_of_memset_entail_wit_2 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memset_entail_wit_2 := by
  right
  intro c n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  exact ⟨(SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.repeat_Z_tail c i (by assumption)).symm,hs.2⟩

theorem proof_of_memset_return_wit_1 : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memset_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Engineering.string.memory_goal.memset_return_wit_1
  simp only [char_context_eq]
  right
  intro s c n i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
  have he : i = n := by omega
  subst i
  intro state hs
  exact hs

end SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual
