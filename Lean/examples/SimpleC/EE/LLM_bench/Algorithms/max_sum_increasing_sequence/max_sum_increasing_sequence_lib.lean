import SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib
import AUXLib.ListLib.Arithmetic
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_lib
open AUXLib MaxMinLib
namespace LIS
export SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib
  (StrictlyIncreasingValues ValidIncreasingSubsequence ValidIncreasingSubsequenceEndingAt snoc_length snoc_old snoc_last valid_single valid_extend valid_end valid_split valid_limit valid_step_cases list_last max_id)
end LIS
def MSISStrictlyIncreasingValues (l idxs : List Int) : Prop := ∀ p q,0≤p ∧ p<q ∧ q<Zlength idxs → Znth (Znth p idxs 0) l 0<Znth (Znth q idxs 0) l 0
def MSISValidSubsequence (l : List Int) (limit : Int) (idxs : List Int) : Prop := (0≤limit ∧ limit≤Zlength l) ∧ 0<Zlength idxs ∧ Forall (fun idx=>0≤idx ∧ idx<limit) idxs ∧ mono_inc idxs ∧ MSISStrictlyIncreasingValues l idxs
def MSISSubsequenceSum (l idxs : List Int) : Int := AUXLib.sum (idxs.map (fun idx=>Znth idx l 0))
def MSISPrefix (l : List Int) (limit ans : Int) : Prop := max_value_of_subset (·≤·) (MSISValidSubsequence l limit) (MSISSubsequenceSum l) ans
def MSISMaximum (l : List Int) (ans : Int) : Prop := MSISPrefix l (Zlength l) ans
def MSISValidSubsequenceEndingAt (l : List Int) (i : Int) (idxs : List Int) : Prop := (0≤i ∧ i<Zlength l) ∧ MSISValidSubsequence l (i+1) idxs ∧ ∃ pre,idxs=pre++[i]
def MSISEndingAt (l : List Int) (i ans : Int) : Prop := max_value_of_subset (·≤·) (MSISValidSubsequenceEndingAt l i) (MSISSubsequenceSum l) ans
def MSISDPTablePrefix (l dp : List Int) (hi : Int) : Prop := ∀ k,0≤k ∧ k<hi → MSISEndingAt l k (Znth k dp 0)
def MSISInnerCandidate (l dp : List Int) (i scanned candidate : Int) : Prop := candidate=Znth i l 0 ∨ ∃ k,(0≤k ∧ k<scanned) ∧ Znth k l 0<Znth i l 0 ∧ candidate=Znth k dp 0+Znth i l 0
def MSISInnerProgress (l dp : List Int) (i scanned : Int) : Prop := MSISDPTablePrefix l dp i ∧ max_value_of_subset (·≤·) (MSISInnerCandidate l dp i scanned) id (Znth i dp 0)
def MSISBestSoFar (l : List Int) (limit ans : Int) : Prop := MSISPrefix l limit ans

theorem valid_bridge (l xs : List Int) (n : Int) : MSISValidSubsequence l n xs ↔ LIS.ValidIncreasingSubsequence l n xs ∧ 0<Zlength xs := by
  constructor
  · intro h;exact ⟨⟨h.1.1,h.1.2,h.2.2⟩,h.2.1⟩
  · rintro ⟨h,hn⟩;exact ⟨⟨h.1,h.2.1⟩,hn,h.2.2⟩
theorem end_bridge (l xs : List Int) (i : Int) : MSISValidSubsequenceEndingAt l i xs ↔ LIS.ValidIncreasingSubsequenceEndingAt l i xs := by
  constructor
  · intro h;exact ⟨h.1,((valid_bridge l xs (i+1)).mp h.2.1).1,h.2.2⟩
  · intro h
    refine ⟨h.1,(valid_bridge l xs (i+1)).mpr ⟨h.2.1,?_⟩,h.2.2⟩
    obtain ⟨pre,he⟩:=h.2.2
    rw[he,LIS.snoc_length];have hn:=Zlength_nonneg pre;omega
theorem valid_single (l : List Int) (i : Int) (hi:0≤i ∧ i<Zlength l) : MSISValidSubsequenceEndingAt l i [i] := (end_bridge l [i] i).mpr (LIS.valid_single l i hi)
theorem valid_extend (l xs : List Int) (k i : Int) (hx:MSISValidSubsequenceEndingAt l k xs) (hi:0≤i ∧ i<Zlength l) (hki:k<i) (hval:Znth k l 0<Znth i l 0) : MSISValidSubsequenceEndingAt l i (xs++[i]) :=
  (end_bridge l _ i).mpr (LIS.valid_extend l xs k i ((end_bridge l xs k).mp hx) hi hki hval)
theorem valid_split (l xs : List Int) (i : Int) (h:MSISValidSubsequenceEndingAt l i xs) : xs=[i] ∨ ∃ ys k,xs=ys++[i] ∧ MSISValidSubsequenceEndingAt l k ys ∧ k<i ∧ Znth k l 0<Znth i l 0 := by
  rcases LIS.valid_split l xs i ((end_bridge l xs i).mp h) with he|⟨ys,k,he,hk,hki,hv⟩
  · exact Or.inl he
  · exact Or.inr ⟨ys,k,he,(end_bridge l ys k).mpr hk,hki,hv⟩
theorem sum_single (l : List Int) (i : Int) : MSISSubsequenceSum l [i]=Znth i l 0 := by
  unfold MSISSubsequenceSum
  simp only[List.map_cons,List.map_nil,AUXLib.sum,List.foldr_cons,List.foldr_nil,Int.add_zero]
theorem sum_snoc (l xs : List Int) (i : Int) : MSISSubsequenceSum l (xs++[i])=MSISSubsequenceSum l xs+Znth i l 0 := by
  unfold MSISSubsequenceSum
  rw[List.map_append,AUXLib.sum_app]
  simp only[List.map_cons,List.map_nil,AUXLib.sum,List.foldr_cons,List.foldr_nil,Int.add_zero]

theorem inner_complete (l dp : List Int) (i : Int) (hi:0≤i ∧ i<Zlength l) (h:MSISInnerProgress l dp i i) : MSISDPTablePrefix l dp (i+1) := by
  have forward:∀ c,MSISInnerCandidate l dp i i c → ∃ xs,MSISValidSubsequenceEndingAt l i xs ∧ MSISSubsequenceSum l xs=c := by
    intro c hc
    rcases hc with rfl|⟨k,hk,hv,rfl⟩
    · exact ⟨[i],valid_single l i hi,sum_single l i⟩
    · obtain ⟨xs,⟨hx,hu⟩,he⟩:=h.1 k hk
      exact ⟨xs++[i],valid_extend l xs k i hx hi hk.2 hv,by rw[sum_snoc];omega⟩
  have backward:∀ xs,MSISValidSubsequenceEndingAt l i xs → ∃ c,MSISInnerCandidate l dp i i c ∧ MSISSubsequenceSum l xs≤c := by
    intro xs hx
    rcases valid_split l xs i hx with rfl|⟨ys,k,rfl,hk,hki,hv⟩
    · exact ⟨Znth i l 0,Or.inl rfl,by rw[sum_single]⟩
    · obtain ⟨best,⟨hb,hu⟩,he⟩:=h.1 k ⟨hk.1.1,hki⟩
      have hl:=hu ys hk
      exact ⟨Znth k dp 0+Znth i l 0,Or.inr ⟨k,⟨hk.1.1,hki⟩,hv,rfl⟩,by rw[sum_snoc];omega⟩
  have hend:MSISEndingAt l i (Znth i dp 0) := by
    obtain ⟨c,⟨hc,hu⟩,he⟩:=h.2
    obtain ⟨xs,hx,hlen⟩:=forward c hc
    refine ⟨xs,⟨hx,?_⟩,by change MSISSubsequenceSum l xs=Znth i dp 0;exact hlen.trans he⟩
    intro ys hy
    obtain ⟨v,hv,hvy⟩:=backward ys hy
    have hh:=hu v hv
    change v≤c at hh
    omega
  intro k hk
  by_cases hki:k<i
  · exact h.1 k ⟨hk.1,hki⟩
  · have he:k=i := by omega
    exact he ▸ hend

theorem max_id {P : Int → Prop} {v : Int} : max_value_of_subset (·≤·) P id v ↔ P v ∧ ∀ w,P w → w≤v := by
  constructor
  · rintro ⟨x,⟨hx,hu⟩,he⟩
    change x=v at he
    subst x
    exact ⟨hx,hu⟩
  · intro h;exact ⟨v,h,rfl⟩
theorem inner_initial (l dp : List Int) (i : Int) (hlen:Zlength dp=i) (h:MSISDPTablePrefix l dp i) : MSISInnerProgress l (dp++[Znth i l 0]) i 0 := by
  have hlast:Znth i (dp++[Znth i l 0]) 0=Znth i l 0 := by rw[←hlen,LIS.snoc_last]
  refine ⟨?_,max_id.mpr ⟨?_,?_⟩⟩
  · intro k hk
    rw[LIS.snoc_old dp (Znth i l 0) k ⟨hk.1,by omega⟩]
    exact h k hk
  · rw[hlast];exact Or.inl rfl
  · intro v hv
    rw[hlast]
    rcases hv with rfl|⟨k,hk,_,_⟩ <;> omega
theorem inner_skip (l dp : List Int) (i j : Int) (h:MSISInnerProgress l dp i j) (hj:0≤j) (skip:Znth j l 0≥Znth i l 0 ∨ Znth j dp 0+Znth i l 0≤Znth i dp 0) : MSISInnerProgress l dp i (j+1) := by
  obtain ⟨hc,hu⟩:=max_id.mp h.2
  refine ⟨h.1,max_id.mpr ⟨?_,?_⟩⟩
  · rcases hc with hc|⟨k,hk,hv,he⟩
    · exact Or.inl hc
    · exact Or.inr ⟨k,⟨hk.1,by omega⟩,hv,he⟩
  · intro v hv
    rcases hv with rfl|⟨k,hk,hv,rfl⟩
    · exact hu (Znth i l 0) (Or.inl rfl)
    · by_cases hkj:k<j
      · exact hu _ (Or.inr ⟨k,⟨hk.1,hkj⟩,hv,rfl⟩)
      · have he:k=j := by omega
        subst k
        rcases skip with hs|hs <;> omega
theorem inner_take (l dp : List Int) (i j : Int) (hi:0≤i ∧ i<Zlength dp) (hj:0≤j ∧ j<i) (h:MSISInnerProgress l dp i j) (hv:Znth j l 0<Znth i l 0) (ht:Znth i dp 0<Znth j dp 0+Znth i l 0) : MSISInnerProgress l (replace_Znth i (Znth j dp 0+Znth i l 0) dp) i (j+1) := by
  let value:=Znth j dp 0+Znth i l 0
  let ds:=replace_Znth i value dp
  have hold:∀ k,0≤k ∧ k<i → Znth k ds 0=Znth k dp 0 := by
    intro k hk
    exact Znth_replace_Znth_Diff 0 dp i k value hi ⟨hk.1,by omega⟩ (by omega)
  have hlast:Znth i ds 0=value := Znth_replace_Znth_Same 0 dp i value hi
  obtain ⟨hc,hu⟩:=max_id.mp h.2
  change MSISDPTablePrefix l ds i ∧ max_value_of_subset (·≤·) (MSISInnerCandidate l ds i (j+1)) id (Znth i ds 0)
  refine ⟨?_,max_id.mpr ⟨?_,?_⟩⟩
  · intro k hk;rw[hold k hk];exact h.1 k hk
  · rw[hlast]
    exact Or.inr ⟨j,⟨hj.1,by omega⟩,hv,by rw[hold j hj]⟩
  · intro v hv'
    rw[hlast]
    change v≤Znth j dp 0+Znth i l 0
    rcases hv' with rfl|⟨k,hk,hval,hvalue⟩
    · have hh:=hu (Znth i l 0) (Or.inl rfl);omega
    · rw[hold k ⟨hk.1,by omega⟩] at hvalue
      by_cases he:k=j
      · subst k;omega
      · have hh:=hu v (Or.inr ⟨k,⟨hk.1,by omega⟩,hval,hvalue⟩);omega


theorem valid_one (l xs : List Int) (h:MSISValidSubsequence l 1 xs) : xs=[0] := by
  rcases LIS.list_last xs with rfl|⟨ys,k,rfl⟩
  · have hh:=h.2.1;rw[Zlength_nil] at hh;omega
  · have hk:0≤k ∧ k<1 := h.2.2.1.mem (List.mem_append_right ys (List.mem_cons_self))
    have he:k=0 := by omega
    subst k
    have hend:=LIS.valid_end l ys 0 1 ((valid_bridge l _ 1).mp h).1
    rcases LIS.valid_split l (ys++[0]) 0 hend with he|⟨zs,k,he,hk,hlt,hval⟩
    · exact he
    · have hh:=hk.1.1;omega
theorem initial (l : List Int) (hl:0<Zlength l) : MSISDPTablePrefix l [Znth 0 l 0] 1 ∧ MSISBestSoFar l 1 (Znth 0 l 0) := by
  have hv:=valid_single l 0 ⟨by omega,hl⟩
  constructor
  · intro k hk
    have he:k=0 := by omega
    subst k
    rw[Znth0_cons]
    refine ⟨[0],⟨hv,?_⟩,sum_single l 0⟩
    intro xs hx;rw[valid_one l xs hx.2.1]
  · refine ⟨[0],⟨hv.2.1,?_⟩,sum_single l 0⟩
    intro xs hx;rw[valid_one l xs hx]
theorem valid_limit (l xs : List Int) (i j : Int) (h:MSISValidSubsequence l i xs) (hij:i≤j) (hj:j≤Zlength l) : MSISValidSubsequence l j xs :=
  (valid_bridge l xs j).mpr ⟨LIS.valid_limit l xs i j ((valid_bridge l xs i).mp h).1 hij hj,h.2.1⟩
theorem valid_step_cases (l xs : List Int) (i : Int) (hi:0≤i) (h:MSISValidSubsequence l (i+1) xs) : MSISValidSubsequence l i xs ∨ MSISValidSubsequenceEndingAt l i xs := by
  rcases LIS.valid_step_cases l xs i hi ((valid_bridge l xs (i+1)).mp h).1 with hp|he
  · exact Or.inl ((valid_bridge l xs i).mpr ⟨hp,h.2.1⟩)
  · exact Or.inr ((end_bridge l xs i).mpr he)
theorem prefix_step (l : List Int) (i a b : Int) (hi:0≤i ∧ i<Zlength l) (ha:MSISPrefix l i a) (hb:MSISEndingAt l i b) : MSISPrefix l (i+1) (max a b) := by
  obtain ⟨xs,⟨hx,hux⟩,hex⟩:=ha
  obtain ⟨ys,⟨hy,huy⟩,hey⟩:=hb
  have hbound:∀ zs,MSISValidSubsequence l (i+1) zs → MSISSubsequenceSum l zs≤max a b := by
    intro zs hz
    rcases valid_step_cases l zs i hi.1 hz with hz|hz
    · have hh:=hux zs hz;exact le_trans (by omega) (le_max_left a b)
    · have hh:=huy zs hz;exact le_trans (by omega) (le_max_right a b)
  by_cases hab:a≤b
  · rw[max_eq_right hab]
    refine ⟨ys,⟨hy.2.1,?_⟩,hey⟩
    intro zs hz;have hh:=hbound zs hz;rw[max_eq_right hab] at hh;omega
  · rw[max_eq_left (by omega)]
    refine ⟨xs,⟨valid_limit l xs i (i+1) hx (by omega) (by omega),?_⟩,hex⟩
    intro zs hz;have hh:=hbound zs hz;rw[max_eq_left (by omega)] at hh;omega
theorem best_step (l dp : List Int) (i ans : Int) (hi:0≤i ∧ i<Zlength l) (h:MSISBestSoFar l i ans) (hd:MSISDPTablePrefix l dp (i+1)) : MSISBestSoFar l (i+1) (max ans (Znth i dp 0)) :=
  prefix_step l i ans (Znth i dp 0) hi h (hd i ⟨hi.1,by omega⟩)

end SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_lib
