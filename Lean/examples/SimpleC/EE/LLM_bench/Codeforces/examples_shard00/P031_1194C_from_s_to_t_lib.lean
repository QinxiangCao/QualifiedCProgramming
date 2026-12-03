import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Perm.Subperm
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib
open AUXLib
namespace Bits
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib (Mapping mapping_sublist sublist_mapping mono_map_shift)
end Bits
def CanInsertFromPool (s p t : List Int) : Prop := ∃ inserted,(∃ unused,p.Perm (inserted++unused)) ∧ ∃ positions,Zlength positions=Zlength s ∧ (∀ i,0≤i ∧ i<Zlength s → (0≤Znth i positions 0 ∧ Znth i positions 0<Zlength t) ∧ Znth (Znth i positions 0) t 0=Znth i s 0) ∧ mono_inc positions ∧ (s++inserted).Perm t
def Pre (s t p : List Int) : Prop := (1≤Zlength s ∧ Zlength s≤100) ∧ (1≤Zlength t ∧ Zlength t≤100) ∧ (1≤Zlength p ∧ Zlength p≤100) ∧ Forall (fun c=>97≤c ∧ c≤122) s ∧ Forall (fun c=>97≤c ∧ c≤122) t ∧ Forall (fun c=>97≤c ∧ c≤122) p
def Spec (s t p : List Int) (out : Int) : Prop := (out=0 ∨ out=1) ∧ (out=1 ↔ CanInsertFromPool s p t)
def PrefixEmbedding (source target : List Int) (source_len target_len : Int) : Prop := ∃ positions,Zlength positions=source_len ∧ mono_inc positions ∧ ∀ k,0≤k ∧ k<source_len → (0≤Znth k positions 0 ∧ Znth k positions 0<target_len) ∧ Znth (Znth k positions 0) target 0=Znth k source 0
def GreedyPrefixMatch (source target : List Int) (target_len matched : Int) : Prop := (0≤matched ∧ matched≤Zlength source) ∧ (0≤target_len ∧ target_len≤Zlength target) ∧ PrefixEmbedding source target matched target_len ∧ ∀ k,0≤k ∧ k≤Zlength source → PrefixEmbedding source target k target_len → k≤matched
def IsSubsequence (s t : List Int) : Prop := PrefixEmbedding s t (Zlength s) (Zlength t)
def NoSubsequence (s t : List Int) : Prop := ¬IsSubsequence s t
def LetterCount (s : List Int) (c : Int) : Int := s.count c
def CountState (s p t : List Int) (si pi ti : Int) (counts : List Int) : Prop := Zlength counts=26 ∧ ∀ c,0≤c ∧ c<26 → Znth c counts 0=LetterCount (sublist 0 si s) (97+c)+LetterCount (sublist 0 pi p) (97+c)-LetterCount (sublist 0 ti t) (97+c)
def NonnegativeCounts (counts : List Int) : Prop := ∀ c,0≤c ∧ c<26 → 0≤Znth c counts 0
def SupplyShortage (s p t : List Int) : Prop := ∃ c,(0≤c ∧ c<26) ∧ LetterCount (s++p) (97+c)<LetterCount t (97+c)

theorem snoc_length (xs : List Int) (x : Int) : Zlength (xs++[x])=Zlength xs+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil];omega
theorem snoc_old (xs : List Int) (x i : Int) (hi:0≤i ∧ i<Zlength xs) : Znth i (xs++[x]) 0=Znth i xs 0 := ListLib.app_Znth1 0 xs [x] i hi
theorem snoc_last (xs : List Int) (x : Int) : Znth (Zlength xs) (xs++[x]) 0=x := by
  rw[AUXLib.app_Znth2 0 xs [x] (Zlength xs) (by omega)]
  simp only[Int.sub_self,Znth0_cons]
theorem sub_length (xs : List Int) (i : Int) (hi:0≤i ∧ i≤Zlength xs) : Zlength (sublist 0 i xs)=i := ListLib.Zlength_sublist0 i xs hi
theorem sub_nth (xs : List Int) (i k : Int) (hk:0≤k ∧ k<i) : Znth k (sublist 0 i xs) 0=Znth k xs 0 := ListLib.Znth_sublist0 0 k i xs hk
theorem greedy_zero (s t : List Int) : GreedyPrefixMatch s t 0 0 := by
  refine ⟨⟨by omega,Zlength_nonneg s⟩,⟨by omega,Zlength_nonneg t⟩,⟨[],rfl,mono_inc_nil,?_⟩,?_⟩
  · intro k hk;omega
  · intro k hk he
    by_contra hn
    obtain ⟨ids,hl,hm,hv⟩:=he
    have hh:=hv 0 ⟨by omega,by omega⟩
    omega
theorem embedding_drop (s t : List Int) (i j : Int) (hi:0<i) (h:PrefixEmbedding s t i (j+1)) : PrefixEmbedding s t (i-1) j := by
  obtain ⟨ids,hl,hm,hv⟩:=h
  have hb:0≤i-1 ∧ i-1≤Zlength ids := by omega
  refine ⟨sublist 0 (i-1) ids,ListLib.Zlength_sublist0 _ _ hb,?_,?_⟩
  · intro x y hx hxy hy
    rw[sub_length ids (i-1) hb] at hy
    rw[sub_nth ids (i-1) x ⟨hx,by omega⟩,sub_nth ids (i-1) y ⟨by omega,hy⟩]
    exact hm x y hx hxy (by omega)
  · intro k hk
    rw[sub_nth ids (i-1) k hk]
    have hh:=hv k ⟨hk.1,by omega⟩
    have hlast:=hv (i-1) ⟨by omega,by omega⟩
    have hord:=hm k (i-1) hk.1 hk.2 (by omega)
    exact ⟨⟨hh.1.1,by omega⟩,hh.2⟩
theorem embedding_weaken (s t : List Int) (i j j' : Int) (h:PrefixEmbedding s t i j) (hj:j≤j') : PrefixEmbedding s t i j' := by
  obtain ⟨ids,hl,hm,hv⟩:=h
  refine ⟨ids,hl,hm,?_⟩
  intro k hk;have hh:=hv k hk;exact ⟨⟨hh.1.1,by omega⟩,hh.2⟩
theorem greedy_equal (s t : List Int) (i j : Int) (hi:0≤i ∧ i<Zlength s) (hj:0≤j ∧ j<Zlength t) (he:Znth i s 0=Znth j t 0) (h:GreedyPrefixMatch s t j i) : GreedyPrefixMatch s t (j+1) (i+1) := by
  obtain ⟨ids,hl,hm,hv⟩:=h.2.2.1
  refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨ids++[j],by rw[snoc_length,hl],?_,?_⟩,?_⟩
  · intro x y hx hxy hy
    rw[snoc_length] at hy
    by_cases hyo:y<Zlength ids
    · rw[snoc_old ids j x ⟨hx,by omega⟩,snoc_old ids j y ⟨by omega,hyo⟩]
      exact hm x y hx hxy hyo
    · have he:y=Zlength ids := by omega
      rw[he,snoc_last,snoc_old ids j x ⟨hx,by omega⟩]
      exact (hv x ⟨hx,by omega⟩).1.2
  · intro k hk
    by_cases hki:k<i
    · rw[snoc_old ids j k ⟨hk.1,by omega⟩]
      have hh:=hv k ⟨hk.1,hki⟩
      exact ⟨⟨hh.1.1,by omega⟩,hh.2⟩
    · have hki:k=i := by omega
      subst k
      rw[show Znth i (ids++[j]) 0=j by simpa only[hl] using snoc_last ids j]
      exact ⟨⟨hj.1,by omega⟩,he.symm⟩
  · intro k hk hkembed
    by_cases hk0:k≤0
    · omega
    · have hh:=h.2.2.2 (k-1) ⟨by omega,by omega⟩ (embedding_drop s t k j (by omega) hkembed)
      omega
theorem greedy_skip (s t : List Int) (i j : Int) (hi:0≤i ∧ i<Zlength s) (hj:0≤j ∧ j<Zlength t) (he:Znth i s 0≠Znth j t 0) (h:GreedyPrefixMatch s t j i) : GreedyPrefixMatch s t (j+1) i := by
  refine ⟨h.1,⟨by omega,by omega⟩,embedding_weaken s t i j (j+1) h.2.2.1 (by omega),?_⟩
  intro k hk hkembed
  by_contra hn
  have hd:=embedding_drop s t k j (by omega) hkembed
  have hmax:=h.2.2.2 (k-1) ⟨by omega,by omega⟩ hd
  have hki:k=i+1 := by omega
  subst k
  obtain ⟨ids,hl,hm,hv⟩:=hkembed
  have hlast:=hv i ⟨hi.1,by omega⟩
  have hpos:Znth i ids 0=j := by
    by_contra hp
    have heb:PrefixEmbedding s t (i+1) j := by
      refine ⟨ids,hl,hm,?_⟩
      intro x hx
      have hh:=hv x hx
      refine ⟨⟨hh.1.1,?_⟩,hh.2⟩
      by_cases hxi:x<i
      · have hord:=hm x i hx.1 hxi (by omega);omega
      · have hxi:x=i := by omega
        subst x;omega
    have hh:=h.2.2.2 (i+1) hk heb
    omega
  rw[hpos] at hlast
  exact he hlast.2.symm
theorem greedy_full (s t : List Int) (i j : Int) (hi:i=Zlength s) (hj:0≤j ∧ j<Zlength t) (h:GreedyPrefixMatch s t j i) : GreedyPrefixMatch s t (j+1) i := by
  refine ⟨h.1,⟨by omega,by omega⟩,embedding_weaken s t i j (j+1) h.2.2.1 (by omega),?_⟩
  intro k hk _;omega
theorem greedy_complete (s t : List Int) (i : Int) (h:GreedyPrefixMatch s t (Zlength t) i) : (i=Zlength s → IsSubsequence s t) ∧ (i<Zlength s → NoSubsequence s t) := by
  constructor
  · intro he;change PrefixEmbedding s t (Zlength s) (Zlength t);rw[←he];exact h.2.2.1
  · intro hi hs
    have hh:=h.2.2.2 (Zlength s) ⟨Zlength_nonneg s,le_refl _⟩ hs
    omega

theorem count_bounds (s : List Int) (c : Int) : 0≤LetterCount s c ∧ LetterCount s c≤Zlength s := by
  have h: s.count c≤s.length := List.count_le_length
  change (0:Int)≤(s.count c:Int) ∧ (s.count c:Int)≤(s.length:Int)
  omega
theorem count_append (s t : List Int) (c : Int) : LetterCount (s++t) c=LetterCount s c+LetterCount t c := by
  unfold LetterCount
  rw[List.count_append,Nat.cast_add]
theorem count_snoc (s : List Int) (x c : Int) : LetterCount (s++[x]) c=LetterCount s c+if x=c then 1 else 0 := by
  rw[count_append]
  by_cases he:x=c
  · subst x;simp only[LetterCount,List.count_singleton,beq_self_eq_true,ite_true,Nat.cast_one]
  · simp only[LetterCount,List.count_singleton,beq_eq_false_iff_ne.mpr he,Bool.false_eq_true,ite_false,he,Nat.cast_zero]
theorem sub_snoc (s : List Int) (i : Int) (hi:0≤i ∧ i<Zlength s) : sublist 0 (i+1) s=sublist 0 i s++[Znth i s 0] := by
  rw[sublist_split 0 (i+1) i s ⟨by omega,hi.1⟩ ⟨by omega,by omega⟩,sublist_single 0 i s hi]
theorem count_step (s : List Int) (i c : Int) (hi:0≤i ∧ i<Zlength s) : LetterCount (sublist 0 (i+1) s) c=LetterCount (sublist 0 i s) c+if Znth i s 0=c then 1 else 0 := by rw[sub_snoc s i hi,count_snoc]
theorem count_sub_bound (s : List Int) (i c : Int) (hi:0≤i ∧ i≤Zlength s) : 0≤LetterCount (sublist 0 i s) c ∧ LetterCount (sublist 0 i s) c≤Zlength s := by
  have hb:=count_bounds (sublist 0 i s) c
  rw[sub_length s i hi] at hb
  omega
theorem count_prefix_le (s : List Int) (i c : Int) (hi:0≤i ∧ i≤Zlength s) : LetterCount (sublist 0 i s) c≤LetterCount s c := by
  have he:sublist 0 (Zlength s) s=sublist 0 i s++sublist i (Zlength s) s := sublist_split 0 (Zlength s) i s ⟨by omega,hi.1⟩ ⟨hi.2,le_refl _⟩
  rw[sublist_self s (Zlength s) rfl] at he
  have hc:=congrArg (fun xs=>LetterCount xs c) he
  dsimp only at hc
  rw[count_append] at hc
  have hb:=count_bounds (sublist i (Zlength s) s) c
  omega
theorem state_bound (s p t counts : List Int) (si pi ti c : Int) (h:CountState s p t si pi ti counts) (hs:0≤si ∧ si≤Zlength s) (hp:0≤pi ∧ pi≤Zlength p) (ht:0≤ti ∧ ti≤Zlength t) (hc:0≤c ∧ c<26) : -Zlength t≤Znth c counts 0 ∧ Znth c counts 0≤Zlength s+Zlength p := by
  rw[h.2 c hc]
  have h1:=count_sub_bound s si (97+c) hs
  have h2:=count_sub_bound p pi (97+c) hp
  have h3:=count_sub_bound t ti (97+c) ht
  omega
theorem index_mapping (t ids s : List Int) (hl:Zlength ids=Zlength s) (hv:∀ k,0≤k ∧ k<Zlength s → (0≤Znth k ids 0 ∧ Znth k ids 0<Zlength t) ∧ Znth (Znth k ids 0) t 0=Znth k s 0) : Bits.Mapping t ids s := by
  induction ids generalizing s with
  | nil => cases s with
    | nil => exact Forall2.nil
    | cons x s => rw[Zlength_nil,Zlength_cons] at hl;have hn:=Zlength_nonneg s;omega
  | cons i ids ih => cases s with
    | nil => rw[Zlength_nil,Zlength_cons] at hl;have hn:=Zlength_nonneg ids;omega
    | cons x s =>
      have hn:=Zlength_nonneg s
      have hh:=hv 0 ⟨by omega,by rw[Zlength_cons];omega⟩
      simp only[Znth0_cons] at hh
      refine Forall2.cons ⟨hh.1,hh.2.symm⟩ (ih s (by rw[Zlength_cons,Zlength_cons] at hl;omega) ?_)
      intro k hk
      have hh:=hv (k+1) ⟨by omega,by rw[Zlength_cons];omega⟩
      rw[Znth_cons 0 (k+1) i ids (by omega),Znth_cons 0 (k+1) x s (by omega),show k+1-1=k by omega] at hh
      exact hh
theorem embedding_sublist (s t : List Int) (h:IsSubsequence s t) : s.Sublist t := by
  obtain ⟨ids,hl,hm,hv⟩:=h
  exact Bits.mapping_sublist t ids s (index_mapping t ids s hl hv) hm
theorem counts_decompose (xs ys : List Int) (h:∀ c,LetterCount xs c≤LetterCount ys c) : ∃ rest,ys.Perm (xs++rest) := by
  have hp:xs.Subperm ys := List.subperm_iff_count.mpr (fun c=>by have hh:=h c;unfold LetterCount at hh;omega)
  obtain ⟨zs,hzs,hsub⟩:=List.subperm_iff.mp hp
  obtain ⟨rest,hr⟩:=hsub.exists_perm_append
  exact ⟨rest,hzs.symm.trans hr⟩
theorem insertion_of_supply (s p t : List Int) (hs:IsSubsequence s t) (hc:∀ c,LetterCount t c≤LetterCount (s++p) c) : CanInsertFromPool s p t := by
  obtain ⟨ins,hins⟩:=(embedding_sublist s t hs).exists_perm_append
  have hi:∀ c,LetterCount ins c≤LetterCount p c := by
    intro c
    have he:LetterCount t c=LetterCount (s++ins) c := congrArg Int.ofNat (hins.count_eq c)
    have hh:=hc c
    rw[count_append] at he hh
    omega
  obtain ⟨unused,hu⟩:=counts_decompose ins p hi
  obtain ⟨ids,hl,hm,hv⟩:=hs
  exact ⟨ins,⟨unused,hu⟩,ids,hl,hv,hm,hins.symm⟩
theorem insertion_subsequence (s p t : List Int) (h:CanInsertFromPool s p t) : IsSubsequence s t := by
  obtain ⟨ins,hu,ids,hl,hv,hm,hp⟩:=h
  exact ⟨ids,hl,hm,hv⟩
theorem shortage_excludes (s p t : List Int) (hs:SupplyShortage s p t) : ¬CanInsertFromPool s p t := by
  rintro ⟨ins,⟨unused,hu⟩,ids,hl,hv,hm,hp⟩
  obtain ⟨c,hc,hs⟩:=hs
  have he:LetterCount p (97+c)=LetterCount (ins++unused) (97+c) := congrArg Int.ofNat (hu.count_eq _)
  have he':LetterCount (s++ins) (97+c)=LetterCount t (97+c) := congrArg Int.ofNat (hp.count_eq _)
  rw[count_append] at he he' hs
  have hn:=count_bounds unused (97+c)
  omega

theorem state_zero (s p t : List Int) : CountState s p t 0 0 0 (List.replicate 26 0) := by
  refine ⟨?_,?_⟩
  · exact congrArg Int.ofNat (List.length_replicate (n:=26) (a:=(0:Int)))
  · intro c hc
    change Znth c (AUXLib.«repeat» 0 26) 0=0+0-0
    rw[Znth_repeat];rfl
theorem nonneg_zero : NonnegativeCounts (List.replicate 26 0) := by
  intro c hc
  change 0≤Znth c (AUXLib.«repeat» 0 26) 0
  rw[Znth_repeat]
theorem state_source (s p t counts : List Int) (si pi ti c : Int) (h:CountState s p t si pi ti counts) (hi:0≤si ∧ si<Zlength s) (hc:0≤c ∧ c<26) (he:Znth si s 0=97+c) : CountState s p t (si+1) pi ti (replace_Znth c (Znth c counts 0+1) counts) := by
  have hc':0≤c ∧ c<Zlength counts := by rw[h.1];exact hc
  refine ⟨by rw[Zlength_replace_Znth];exact h.1,?_⟩
  intro k hk
  rw[count_step s si (97+k) hi,he]
  by_cases heq:c=k
  · subst k
    rw[Znth_replace_Znth_Same 0 counts c _ hc',h.2 c hc,if_pos rfl]
    omega
  · rw[Znth_replace_Znth_Diff 0 counts c k _ hc' (by rw[h.1];exact hk) heq,h.2 k hk,if_neg (by omega)]
    omega
theorem state_pool (s p t counts : List Int) (si pi ti c : Int) (h:CountState s p t si pi ti counts) (hi:0≤pi ∧ pi<Zlength p) (hc:0≤c ∧ c<26) (he:Znth pi p 0=97+c) : CountState s p t si (pi+1) ti (replace_Znth c (Znth c counts 0+1) counts) := by
  have hc':0≤c ∧ c<Zlength counts := by rw[h.1];exact hc
  refine ⟨by rw[Zlength_replace_Znth];exact h.1,?_⟩
  intro k hk
  rw[count_step p pi (97+k) hi,he]
  by_cases heq:c=k
  · subst k
    rw[Znth_replace_Znth_Same 0 counts c _ hc',h.2 c hc,if_pos rfl]
    omega
  · rw[Znth_replace_Znth_Diff 0 counts c k _ hc' (by rw[h.1];exact hk) heq,h.2 k hk,if_neg (by omega)]
    omega
theorem state_target (s p t counts : List Int) (si pi ti c : Int) (h:CountState s p t si pi ti counts) (hi:0≤ti ∧ ti<Zlength t) (hc:0≤c ∧ c<26) (he:Znth ti t 0=97+c) : CountState s p t si pi (ti+1) (replace_Znth c (Znth c counts 0-1) counts) := by
  have hc':0≤c ∧ c<Zlength counts := by rw[h.1];exact hc
  refine ⟨by rw[Zlength_replace_Znth];exact h.1,?_⟩
  intro k hk
  rw[count_step t ti (97+k) hi,he]
  by_cases heq:c=k
  · subst k
    rw[Znth_replace_Znth_Same 0 counts c _ hc',h.2 c hc,if_pos rfl]
    omega
  · rw[Znth_replace_Znth_Diff 0 counts c k _ hc' (by rw[h.1];exact hk) heq,h.2 k hk,if_neg (by omega)]
    omega
theorem nonneg_update (counts : List Int) (c v : Int) (hl:Zlength counts=26) (hc:0≤c ∧ c<26) (hv:0≤v) (h:NonnegativeCounts counts) : NonnegativeCounts (replace_Znth c v counts) := by
  intro k hk
  by_cases he:c=k
  · subst k;rw[Znth_replace_Znth_Same 0 counts c v (by rw[hl];exact hc)];exact hv
  · rw[Znth_replace_Znth_Diff 0 counts c k v (by rw[hl];exact hc) (by rw[hl];exact hk) he];exact h k hk
theorem state_shortage (s p t counts : List Int) (ti c : Int) (h:CountState s p t (Zlength s) (Zlength p) ti counts) (ht:0≤ti ∧ ti≤Zlength t) (hc:0≤c ∧ c<26) (hn:Znth c counts 0<0) : SupplyShortage s p t := by
  have hh:=h.2 c hc
  rw[sublist_self s (Zlength s) rfl,sublist_self p (Zlength p) rfl] at hh
  have hb:=count_prefix_le t ti (97+c) ht
  refine ⟨c,hc,?_⟩
  rw[count_append]
  omega
theorem count_outside (s : List Int) (c : Int) (hs:Forall (fun x=>97≤x ∧ x≤122) s) (hc:¬(97≤c ∧ c≤122)) : LetterCount s c=0 := by
  unfold LetterCount
  rw[List.count_eq_zero_of_not_mem (by intro hm;exact hc (hs.mem hm))]
  rfl
theorem state_success (s p t counts : List Int) (hs:IsSubsequence s t) (ht:Forall (fun x=>97≤x ∧ x≤122) t) (h:CountState s p t (Zlength s) (Zlength p) (Zlength t) counts) (hn:NonnegativeCounts counts) : CanInsertFromPool s p t := by
  apply insertion_of_supply s p t hs
  intro c
  by_cases hc:97≤c ∧ c≤122
  · have hr:0≤c-97 ∧ c-97<26 := by omega
    have hh:=h.2 (c-97) hr
    rw[sublist_self s (Zlength s) rfl,sublist_self p (Zlength p) rfl,sublist_self t (Zlength t) rfl,show 97+(c-97)=c by omega] at hh
    have hb:=hn (c-97) hr
    rw[count_append];omega
  · rw[count_outside t c ht hc]
    exact (count_bounds (s++p) c).1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib
