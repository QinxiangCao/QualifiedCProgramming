import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import MaxMinLib.Interface
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib
open AUXLib MaxMinLib
def StrictlyIncreasingValues (l idxs : List Int) : Prop := ∀ p q,0≤p ∧ p<q ∧ q<Zlength idxs → Znth (Znth p idxs 0) l 0<Znth (Znth q idxs 0) l 0
def ValidIncreasingSubsequence (l : List Int) (limit : Int) (idxs : List Int) : Prop := 0≤limit ∧ limit≤Zlength l ∧ Forall (fun idx=>0≤idx ∧ idx<limit) idxs ∧ mono_inc idxs ∧ StrictlyIncreasingValues l idxs
def ValidIncreasingSubsequenceEndingAt (l : List Int) (i : Int) (idxs : List Int) : Prop := (0≤i ∧ i<Zlength l) ∧ ValidIncreasingSubsequence l (i+1) idxs ∧ ∃ pre,idxs=pre++[i]
def LISPrefix (l : List Int) (limit ans : Int) : Prop := max_value_of_subset (·≤·) (ValidIncreasingSubsequence l limit) Zlength ans
def LISLength (l : List Int) (ans : Int) : Prop := LISPrefix l (Zlength l) ans
def LISEndingAtLength (l : List Int) (i ans : Int) : Prop := max_value_of_subset (·≤·) (ValidIncreasingSubsequenceEndingAt l i) Zlength ans
def LISDPTablePrefix (l dp : List Int) (hi : Int) : Prop := ∀ k,0≤k ∧ k<hi → LISEndingAtLength l k (Znth k dp 0)
def LISDPInnerCandidate (l dp : List Int) (i scanned candidate : Int) : Prop := candidate=1 ∨ ∃ k,(0≤k ∧ k<scanned) ∧ Znth k l 0<Znth i l 0 ∧ candidate=Znth k dp 0+1
def LISInnerProgress (l dp : List Int) (i scanned : Int) : Prop := LISDPTablePrefix l dp i ∧ max_value_of_subset (·≤·) (LISDPInnerCandidate l dp i scanned) id (Znth i dp 0)
def LISBestSoFar (l : List Int) (limit ans : Int) : Prop := (limit=0 ∧ ans=1) ∨ (0<limit ∧ LISPrefix l limit ans)

theorem snoc_length (xs : List Int) (x : Int) : Zlength (xs++[x])=Zlength xs+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil];omega
theorem snoc_old (xs : List Int) (x i : Int) (hi:0≤i ∧ i<Zlength xs) : Znth i (xs++[x]) 0=Znth i xs 0 := ListLib.app_Znth1 0 xs [x] i hi
theorem snoc_last (xs : List Int) (x : Int) : Znth (Zlength xs) (xs++[x]) 0=x := by
  rw[AUXLib.app_Znth2 0 xs [x] (Zlength xs) (by omega)]
  simp only[Int.sub_self,Znth0_cons]
theorem valid_single (l : List Int) (i : Int) (hi:0≤i ∧ i<Zlength l) : ValidIncreasingSubsequenceEndingAt l i [i] := by
  refine ⟨hi,⟨by omega,by omega,Forall.cons ⟨hi.1,by omega⟩ Forall.nil,mono_inc_single i,?_⟩,[],rfl⟩
  intro p q hp
  have hl : Zlength ([i] : List Int) = 1 := rfl
  omega
theorem valid_extend (l xs : List Int) (k i : Int) (hx:ValidIncreasingSubsequenceEndingAt l k xs) (hi:0≤i ∧ i<Zlength l) (hki:k<i) (hval:Znth k l 0<Znth i l 0) : ValidIncreasingSubsequenceEndingAt l i (xs++[i]) := by
  rcases hx with ⟨hk,hv,pre,hpre⟩
  have hn:0<Zlength xs := by rw[hpre,snoc_length];have hh:=Zlength_nonneg pre;omega
  have hlast:Znth (Zlength xs-1) xs 0=k := by
    rw[hpre,snoc_length]
    have he:Zlength pre+1-1=Zlength pre := by omega
    rw[he,snoc_last]
  refine ⟨hi,⟨by omega,by omega,?_,?_,?_⟩,xs,rfl⟩
  · apply Forall.iff_forall_mem.mpr
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · have hb:=hv.2.2.1.mem hx;omega
    · have he:=List.mem_singleton.mp hx;subst x;omega
  · intro p q hp hpq hq
    rw[snoc_length] at hq
    by_cases hqo:q<Zlength xs
    · rw[snoc_old xs i p ⟨hp,by omega⟩,snoc_old xs i q ⟨by omega,hqo⟩]
      exact hv.2.2.2.1 p q hp hpq hqo
    · have he:q=Zlength xs := by omega
      rw[he,snoc_last,snoc_old xs i p ⟨hp,by omega⟩]
      have hb:0≤Znth p xs 0 ∧ Znth p xs 0<k+1 := (Forall_Znth _ 0 xs).mp hv.2.2.1 p ⟨hp,by omega⟩
      omega
  · intro p q hp
    have hq:=hp.2.2
    rw[snoc_length] at hq
    by_cases hqo:q<Zlength xs
    · rw[snoc_old xs i p ⟨hp.1,by omega⟩,snoc_old xs i q ⟨by omega,hqo⟩]
      exact hv.2.2.2.2 p q ⟨hp.1,hp.2.1,hqo⟩
    · have he:q=Zlength xs := by omega
      rw[he,snoc_last,snoc_old xs i p ⟨hp.1,by omega⟩]
      by_cases he:p=Zlength xs-1
      · rw[he,hlast];exact hval
      · have hh:=hv.2.2.2.2 p (Zlength xs-1) ⟨hp.1,by omega,by omega⟩
        rw[hlast] at hh;omega

theorem list_last (xs : List Int) : xs=[] ∨ ∃ ys x,xs=ys++[x] := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih with rfl|⟨ys,y,he⟩
    · exact Or.inr ⟨[],x,rfl⟩
    · exact Or.inr ⟨x::ys,y,congrArg (List.cons x) he⟩
theorem valid_prefix (l xs : List Int) (i lim : Int) (h:ValidIncreasingSubsequence l lim (xs++[i])) : ValidIncreasingSubsequence l lim xs := by
  refine ⟨h.1,h.2.1,?_,?_,?_⟩
  · exact Forall.iff_forall_mem.mpr (fun x hx=>h.2.2.1.mem (List.mem_append_left [i] hx))
  · intro p q hp hpq hq
    have hh:=h.2.2.2.1 p q hp hpq (by rw[snoc_length];omega)
    rw[snoc_old xs i p ⟨hp,by omega⟩,snoc_old xs i q ⟨by omega,hq⟩] at hh
    exact hh
  · intro p q hp
    have hh:=h.2.2.2.2 p q ⟨hp.1,hp.2.1,by rw[snoc_length];omega⟩
    rw[snoc_old xs i p ⟨hp.1,by omega⟩,snoc_old xs i q ⟨by omega,hp.2.2⟩] at hh
    exact hh
theorem valid_end (l xs : List Int) (k lim : Int) (h:ValidIncreasingSubsequence l lim (xs++[k])) : ValidIncreasingSubsequenceEndingAt l k (xs++[k]) := by
  have hn:=Zlength_nonneg xs
  have hk:0≤k ∧ k<lim := h.2.2.1.mem (List.mem_append_right xs (List.mem_cons_self))
  have hlim:=h.2.1
  refine ⟨⟨hk.1,by omega⟩,⟨by omega,by omega,?_,h.2.2.2⟩,xs,rfl⟩
  apply (Forall_Znth _ 0 (xs++[k])).mpr
  intro p hp
  have hb:0≤Znth p (xs++[k]) 0 ∧ Znth p (xs++[k]) 0<lim := (Forall_Znth _ 0 _).mp h.2.2.1 p hp
  rw[snoc_length] at hp
  by_cases he:p=Zlength xs
  · rw[he,snoc_last];omega
  · have hh:=h.2.2.2.1 p (Zlength xs) hp.1 (by omega) (by rw[snoc_length];omega)
    rw[snoc_last] at hh
    omega
theorem valid_split (l xs : List Int) (i : Int) (h:ValidIncreasingSubsequenceEndingAt l i xs) : xs=[i] ∨ ∃ ys k,xs=ys++[i] ∧ ValidIncreasingSubsequenceEndingAt l k ys ∧ k<i ∧ Znth k l 0<Znth i l 0 := by
  rcases h with ⟨hi,hv,ys,rfl⟩
  rcases list_last ys with rfl|⟨zs,k,rfl⟩
  · exact Or.inl rfl
  · have hn:=Zlength_nonneg zs
    have hp:=valid_end l zs k (i+1) (valid_prefix l (zs++[k]) i (i+1) hv)
    have hm:=hv.2.2.2.1 (Zlength zs) (Zlength zs+1) hn (by omega) (by rw[snoc_length,snoc_length];omega)
    have hval:=hv.2.2.2.2 (Zlength zs) (Zlength zs+1) ⟨hn,by omega,by rw[snoc_length,snoc_length];omega⟩
    have h1:Znth (Zlength zs) ((zs++[k])++[i]) 0=k := by rw[snoc_old (zs++[k]) i _ ⟨hn,by rw[snoc_length];omega⟩,snoc_last]
    have h2:Znth (Zlength zs+1) ((zs++[k])++[i]) 0=i := by rw[←snoc_length zs k,snoc_last]
    rw[h1,h2] at hm hval
    exact Or.inr ⟨zs++[k],k,rfl,hp,hm,hval⟩

theorem inner_complete (l dp : List Int) (i : Int) (hi:0≤i ∧ i<Zlength l) (h:LISInnerProgress l dp i i) : LISDPTablePrefix l dp (i+1) := by
  have forward:∀ c,LISDPInnerCandidate l dp i i c → ∃ xs,ValidIncreasingSubsequenceEndingAt l i xs ∧ Zlength xs=c := by
    intro c hc
    rcases hc with rfl|⟨k,hk,hv,rfl⟩
    · exact ⟨[i],valid_single l i hi,rfl⟩
    · obtain ⟨xs,⟨hx,hu⟩,he⟩:=h.1 k hk
      exact ⟨xs++[i],valid_extend l xs k i hx hi hk.2 hv,by rw[snoc_length];omega⟩
  have backward:∀ xs,ValidIncreasingSubsequenceEndingAt l i xs → ∃ c,LISDPInnerCandidate l dp i i c ∧ Zlength xs≤c := by
    intro xs hx
    rcases valid_split l xs i hx with rfl|⟨ys,k,rfl,hk,hki,hv⟩
    · exact ⟨1,Or.inl rfl,by rw[Zlength_cons,Zlength_nil];omega⟩
    · obtain ⟨best,⟨hb,hu⟩,he⟩:=h.1 k ⟨hk.1.1,hki⟩
      have hl:=hu ys hk
      exact ⟨Znth k dp 0+1,Or.inr ⟨k,⟨hk.1.1,hki⟩,hv,rfl⟩,by rw[snoc_length];omega⟩
  have hend:LISEndingAtLength l i (Znth i dp 0) := by
    obtain ⟨c,⟨hc,hu⟩,he⟩:=h.2
    obtain ⟨xs,hx,hlen⟩:=forward c hc
    refine ⟨xs,⟨hx,?_⟩,by change Zlength xs=Znth i dp 0;exact hlen.trans he⟩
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
theorem inner_initial (l dp : List Int) (i : Int) (hlen:Zlength dp=i) (h:LISDPTablePrefix l dp i) : LISInnerProgress l (dp++[1]) i 0 := by
  have hlast:Znth i (dp++[1]) 0=1 := by rw[←hlen,snoc_last]
  refine ⟨?_,max_id.mpr ⟨?_,?_⟩⟩
  · intro k hk
    rw[snoc_old dp 1 k ⟨hk.1,by omega⟩]
    exact h k hk
  · rw[hlast];exact Or.inl rfl
  · intro v hv
    rw[hlast]
    rcases hv with rfl|⟨k,hk,_,_⟩ <;> omega
theorem inner_skip (l dp : List Int) (i j : Int) (h:LISInnerProgress l dp i j) (hj:0≤j) (skip:Znth j l 0≥Znth i l 0 ∨ Znth j dp 0+1≤Znth i dp 0) : LISInnerProgress l dp i (j+1) := by
  obtain ⟨hc,hu⟩:=max_id.mp h.2
  refine ⟨h.1,max_id.mpr ⟨?_,?_⟩⟩
  · rcases hc with hc|⟨k,hk,hv,he⟩
    · exact Or.inl hc
    · exact Or.inr ⟨k,⟨hk.1,by omega⟩,hv,he⟩
  · intro v hv
    rcases hv with rfl|⟨k,hk,hv,rfl⟩
    · exact hu 1 (Or.inl rfl)
    · by_cases hkj:k<j
      · exact hu _ (Or.inr ⟨k,⟨hk.1,hkj⟩,hv,rfl⟩)
      · have he:k=j := by omega
        subst k
        rcases skip with hs|hs <;> omega
theorem inner_take (l dp : List Int) (i j : Int) (hi:0≤i ∧ i<Zlength dp) (hj:0≤j ∧ j<i) (h:LISInnerProgress l dp i j) (hv:Znth j l 0<Znth i l 0) (ht:Znth i dp 0<Znth j dp 0+1) : LISInnerProgress l (replace_Znth i (Znth j dp 0+1) dp) i (j+1) := by
  let value:=Znth j dp 0+1
  let ds:=replace_Znth i value dp
  have hold:∀ k,0≤k ∧ k<i → Znth k ds 0=Znth k dp 0 := by
    intro k hk
    exact Znth_replace_Znth_Diff 0 dp i k value hi ⟨hk.1,by omega⟩ (by omega)
  have hlast:Znth i ds 0=value := Znth_replace_Znth_Same 0 dp i value hi
  obtain ⟨hc,hu⟩:=max_id.mp h.2
  change LISDPTablePrefix l ds i ∧ max_value_of_subset (·≤·) (LISDPInnerCandidate l ds i (j+1)) id (Znth i ds 0)
  refine ⟨?_,max_id.mpr ⟨?_,?_⟩⟩
  · intro k hk;rw[hold k hk];exact h.1 k hk
  · rw[hlast]
    exact Or.inr ⟨j,⟨hj.1,by omega⟩,hv,by rw[hold j hj]⟩
  · intro v hv'
    rw[hlast]
    change v≤Znth j dp 0+1
    rcases hv' with rfl|⟨k,hk,hval,hvalue⟩
    · have hh:=hu 1 (Or.inl rfl);omega
    · rw[hold k ⟨hk.1,by omega⟩] at hvalue
      by_cases he:k=j
      · subst k;omega
      · have hh:=hu v (Or.inr ⟨k,⟨hk.1,by omega⟩,hval,hvalue⟩);omega

theorem valid_limit (l xs : List Int) (i j : Int) (h:ValidIncreasingSubsequence l i xs) (hij:i≤j) (hj:j≤Zlength l) : ValidIncreasingSubsequence l j xs := by
  refine ⟨by have hh:=h.1;omega,hj,?_,h.2.2.2⟩
  exact Forall.iff_forall_mem.mpr (fun x hx=>by have hb:=h.2.2.1.mem hx;omega)
theorem valid_step_cases (l xs : List Int) (i : Int) (hi:0≤i) (h:ValidIncreasingSubsequence l (i+1) xs) : ValidIncreasingSubsequence l i xs ∨ ValidIncreasingSubsequenceEndingAt l i xs := by
  rcases list_last xs with rfl|⟨ys,k,rfl⟩
  · exact Or.inl ⟨hi,by have hh:=h.2.1;omega,Forall.nil,mono_inc_nil,h.2.2.2.2⟩
  · have hk:0≤k ∧ k<i+1 := h.2.2.1.mem (List.mem_append_right ys (List.mem_cons_self))
    have he:=valid_end l ys k (i+1) h
    by_cases hki:k=i
    · subst k;exact Or.inr he
    · exact Or.inl (valid_limit l _ (k+1) i he.2.1 (by omega) (by have hh:=h.2.1;omega))
theorem prefix_empty (l : List Int) : LISPrefix l 0 0 := by
  refine ⟨[],⟨⟨by omega,Zlength_nonneg l,Forall.nil,mono_inc_nil,?_⟩,?_⟩,rfl⟩
  · intro p q hp;rw[Zlength_nil] at hp;omega
  · intro xs hx
    cases xs with
    | nil => exact le_refl _
    | cons x xs => have hh:=hx.2.2.1.mem (List.mem_cons_self);omega
theorem prefix_step (l : List Int) (i a b : Int) (hi:0≤i ∧ i<Zlength l) (ha:LISPrefix l i a) (hb:LISEndingAtLength l i b) : LISPrefix l (i+1) (max a b) := by
  obtain ⟨xs,⟨hx,hux⟩,hex⟩:=ha
  obtain ⟨ys,⟨hy,huy⟩,hey⟩:=hb
  have hbound:∀ zs,ValidIncreasingSubsequence l (i+1) zs → Zlength zs≤max a b := by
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
theorem ending_positive (l : List Int) (i v : Int) (hi:0≤i ∧ i<Zlength l) (h:LISEndingAtLength l i v) : 1≤v := by
  obtain ⟨xs,⟨hx,hu⟩,he⟩:=h
  have hh:=hu [i] (valid_single l i hi)
  rw[Zlength_cons,Zlength_nil] at hh
  omega
theorem best_step (l dp : List Int) (i ans : Int) (hi:0≤i ∧ i<Zlength l) (h:LISBestSoFar l i ans) (hd:LISDPTablePrefix l dp (i+1)) : LISBestSoFar l (i+1) (max ans (Znth i dp 0)) := by
  have he:=hd i ⟨hi.1,by omega⟩
  refine Or.inr ⟨by omega,?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨hip,hp⟩
  · have hv:=ending_positive l 0 (Znth 0 dp 0) hi he
    have hh:=prefix_step l 0 0 (Znth 0 dp 0) hi (prefix_empty l) he
    rw[max_eq_right (show (0:Int)≤Znth 0 dp 0 by omega)] at hh
    rw[max_eq_right hv]
    exact hh
  · exact prefix_step l i ans (Znth i dp 0) hi hp he
theorem best_complete (l : List Int) (n ans : Int) (hn:0<n) (hl:Zlength l=n) (h:LISBestSoFar l n ans) : LISLength l ans := by
  rcases h with ⟨he,_⟩|⟨_,hp⟩
  · omega
  · unfold LISLength;rw[hl];exact hp

end SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib
