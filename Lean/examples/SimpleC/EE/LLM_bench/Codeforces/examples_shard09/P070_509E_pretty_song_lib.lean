import SimpleC.SL.LeanPrinterPrelude
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P016_371A_k_periodic_array_lib
import SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_lib
open AUXLib
namespace KP
export SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P016_371A_k_periodic_array_lib (card_indicator)
end KP
namespace LIS
export SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib (snoc_length snoc_old snoc_last)
end LIS
open scoped BigOperators
noncomputable local instance (P:Prop) : Decidable P := Classical.propDecidable P
abbrev R := Real
noncomputable def RSum (lo hi : Int) (f : Int → Real) : Real := ∑ i ∈ Finset.Ico lo hi, f i

theorem triangle_reindex (n : Int) (F : Int → Int → Real) :
    RSum 0 n (fun i=>RSum i n (fun j=>F i j))=
    RSum 1 (n+1) (fun len=>RSum 0 (n-len+1) (fun i=>F i (i+len-1))) := by
  unfold RSum
  dsimp only
  rw[Finset.sum_sigma',Finset.sum_sigma']
  apply Finset.sum_bij (fun (p:Sigma (fun _:Int=>Int)) _=>⟨p.2-p.1+1,p.1⟩)
  · intro p hp
    simp only[Finset.mem_sigma,Finset.mem_Ico] at hp ⊢
    omega
  · intro p hp q hq he
    have h1:=congrArg Sigma.fst he
    have h2:=congrArg (fun (x:Sigma (fun _:Int=>Int))=>x.2) he
    dsimp only at h1 h2
    obtain ⟨x,y⟩:=p;obtain ⟨u,v⟩:=q
    dsimp only at h1 h2
    have hx:x=u := h2
    have hy:y=v := by omega
    subst u;subst v;rfl
  · intro p hp
    refine ⟨⟨p.2,p.2+p.1-1⟩,?_,?_⟩
    · simp only[Finset.mem_sigma,Finset.mem_Ico] at hp ⊢;omega
    · have he:p.2+p.1-1-p.2+1=p.1 := by omega
      simp only[he]
  · intro p hp
    dsimp only
    rw[show p.1+(p.2-p.1+1)-1=p.2 by omega]

def Vowel (c : Int) : Prop := c=73 ∨ c=69 ∨ c=65 ∨ c=79 ∨ c=85 ∨ c=89
def Pre (_ : List Int) : Prop := True
noncomputable def VowelCount (s : List Int) (lo hi : Int) : Int := SumLib.sum (fun q:Int=>(lo≤q ∧ q<hi) ∧ Vowel (Znth q s 0)) (fun _=>1)
noncomputable def Spec (s : List Int) (out : Real) : Prop := out=RSum 0 (Zlength s) (fun i=>RSum i (Zlength s) (fun j=>(VowelCount s i (j+1):Real)/(j-i+1: Int)))
noncomputable def PrettyTerm (s : List Int) (len : Int) : Int := SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength s-len+1) (fun i=>VowelCount s i (i+len))
noncomputable def PrettyTermTable (s terms : List Int) : Prop := Zlength terms=Zlength s ∧ ∀ len,1≤len ∧ len≤Zlength s → Znth (len-1) terms 0=PrettyTerm s len
noncomputable def PrettyTerms (s terms : List Int) (out : Real) : Prop := PrettyTermTable s terms ∧ out=RSum 1 (Zlength s+1) (fun len=>((Znth (len-1) terms 0:Int):Real)/(len:Real))
noncomputable def VowelPrefixCounts (s counts : List Int) : Prop := ∀ k,0≤k ∧ k<Zlength counts → Znth k counts 0=VowelCount s 0 k
noncomputable def PrefixCountTotals (counts totals : List Int) : Prop := ∀ k,0≤k ∧ k<Zlength totals → Znth k totals 0=SumLib.sum (fun q:Int=>0≤q ∧ q<k+1) (fun q=>Znth q counts 0)
noncomputable def PrettyTermPrefix (s terms : List Int) : Prop := ∀ len,1≤len ∧ len≤Zlength terms → Znth (len-1) terms 0=PrettyTerm s len

theorem vowel_sum (s : List Int) (lo hi : Int) : VowelCount s lo hi=SumLib.sum (fun q:Int=>lo≤q ∧ q<hi) (fun q=>if Vowel (Znth q s 0) then 1 else 0) := KP.card_indicator lo hi _
theorem vowel_zero (s : List Int) : VowelCount s 0 0=0 := by rw[vowel_sum];exact SumLib.sum_Z_range_empty 0 0 _ (by omega)
theorem vowel_step (s : List Int) (i : Int) (hi:0≤i) : VowelCount s 0 (i+1)=VowelCount s 0 i+(if Vowel (Znth i s 0) then 1 else 0) := by
  rw[vowel_sum,vowel_sum,SumLib.sum_Z_range_extend_right 0 i _ hi]
theorem vowel_bounds (s : List Int) (lo hi : Int) (h:lo≤hi) : 0≤VowelCount s lo hi ∧ VowelCount s lo hi≤hi-lo := by
  rw[vowel_sum]
  have hh:=SumLib.sum_Z_range_bounds lo hi (fun q=>if Vowel (Znth q s 0) then 1 else 0) 0 1 h (by intro q hq;dsimp only;split <;> omega)
  simpa only[Int.mul_zero,Int.mul_one] using hh
theorem prefix_initial (s : List Int) : VowelPrefixCounts s [0] := by
  intro k hk
  have hl:Zlength ([0]:List Int)=1 := rfl
  have he:k=0 := by omega
  subst k
  rw[Znth0_cons,vowel_zero]
theorem prefix_step (s counts : List Int) (i v : Int) (hl:Zlength counts=i+1) (hi:0≤i) (hp:VowelPrefixCounts s counts) (hv:v=if Vowel (Znth i s 0) then 1 else 0) : VowelPrefixCounts s (counts++[Znth i counts 0+v]) := by
  intro k hk
  rw[LIS.snoc_length] at hk
  by_cases ho:k<Zlength counts
  · rw[LIS.snoc_old counts _ k ⟨hk.1,ho⟩];exact hp k ⟨hk.1,ho⟩
  · have he:k=Zlength counts := by omega
    rw[he,LIS.snoc_last,hp i ⟨hi,by omega⟩,hl,vowel_step s i hi,hv]
theorem prefix_bounds (s counts : List Int) (hp:VowelPrefixCounts s counts) : ∀ k,0≤k ∧ k<Zlength counts → 0≤Znth k counts 0 ∧ Znth k counts 0≤k := by
  intro k hk
  rw[hp k hk]
  simpa only[Int.sub_zero] using vowel_bounds s 0 k hk.1

theorem totals_initial (counts : List Int) : PrefixCountTotals counts [Znth 0 counts 0] := by
  intro k hk
  have hl:Zlength ([Znth 0 counts 0]:List Int)=1 := rfl
  have he:k=0 := by omega
  subst k
  rw[Znth0_cons]
  exact (SumLib.sum_Z_range_single 0 _).symm

theorem totals_step (counts totals : List Int) (i : Int) (hl:Zlength totals=i) (hi:0<i) (hp:PrefixCountTotals counts totals) : PrefixCountTotals counts (totals++[Znth (i-1) totals 0+Znth i counts 0]) := by
  intro k hk
  rw[LIS.snoc_length] at hk
  by_cases ho:k<Zlength totals
  · rw[LIS.snoc_old totals _ k ⟨hk.1,ho⟩];exact hp k ⟨hk.1,ho⟩
  · have he:k=Zlength totals := by omega
    rw[he,LIS.snoc_last,hp (i-1) ⟨by omega,by omega⟩,hl,show i-1+1=i by omega,SumLib.sum_Z_range_extend_right 0 i _ (by omega)]

theorem vowel_window (s counts : List Int) (start len : Int) (hst:0≤start) (hlen:0≤len) (hend:start+len<Zlength counts) (hp:VowelPrefixCounts s counts) : VowelCount s start (start+len)=Znth (start+len) counts 0-Znth start counts 0 := by
  rw[hp (start+len) ⟨by omega,hend⟩,hp start ⟨hst,by omega⟩,vowel_sum,vowel_sum,vowel_sum,SumLib.sum_Z_range_split 0 start (start+len) _ ⟨hst,by omega⟩]
  ring

theorem term_formula (s counts totals : List Int) (n len : Int) (hs:Zlength s=n) (hc:Zlength counts=n+1) (ht:Zlength totals=n+1) (hl:1≤len ∧ len≤n) (hp:VowelPrefixCounts s counts) (hpt:PrefixCountTotals counts totals) : Znth n totals 0-Znth (len-1) totals 0-Znth (n-len) totals 0=PrettyTerm s len := by
  rw[hpt n ⟨by omega,by omega⟩,hpt (len-1) ⟨by omega,by omega⟩,hpt (n-len) ⟨by omega,by omega⟩]
  unfold PrettyTerm
  rw[hs]
  have he:SumLib.sum (fun i:Int=>0≤i ∧ i<n-len+1) (fun i=>VowelCount s i (i+len))=SumLib.sum (fun i:Int=>0≤i ∧ i<n-len+1) (fun i=>Znth (i+len) counts 0-Znth i counts 0) := by
    apply SumLib.sum_ext
    intro i hi
    exact vowel_window s counts i len hi.1 (by omega) (by omega) hp
  rw[he,SumLib.sum_Z_range_sub]
  have hshift:=SumLib.sum_Z_range_shift 0 (n-len+1) len (fun q=>Znth q counts 0)
  rw[show (0:Int)+len=len by omega,show n-len+1+len=n+1 by omega] at hshift
  rw[←hshift,SumLib.sum_Z_range_split 0 len (n+1) _ ⟨by omega,by omega⟩,show len-1+1=len by omega]
  ring

theorem term_bounds (s : List Int) (len : Int) (hl:1≤len ∧ len≤Zlength s) : 0≤PrettyTerm s len ∧ PrettyTerm s len≤Zlength s*Zlength s := by
  have hb:=SumLib.sum_Z_range_bounds 0 (Zlength s-len+1) (fun i=>VowelCount s i (i+len)) 0 len (by omega) (by
    intro i hi
    have hh:=vowel_bounds s i (i+len) (by omega)
    dsimp only
    constructor
    · exact hh.1
    · omega)
  simp only[Int.mul_zero,Int.sub_zero] at hb
  change 0≤PrettyTerm s len ∧ PrettyTerm s len≤_ at hb
  constructor
  · exact hb.1
  · nlinarith[hb.2]
theorem term_prefix_step (s terms : List Int) (len v : Int) (hl:Zlength terms=len-1) (hp:PrettyTermPrefix s terms) (hv:v=PrettyTerm s len) : PrettyTermPrefix s (terms++[v]) := by
  intro k hk
  rw[LIS.snoc_length] at hk
  by_cases ho:k<len
  · rw[LIS.snoc_old terms v (k-1) ⟨by omega,by omega⟩];exact hp k ⟨hk.1,by omega⟩
  · have he:k=len := by omega
    subst k
    rw[←hl,LIS.snoc_last];exact hv
theorem integer_sum_finset (lo hi : Int) (f : Int → Int) : SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) f=∑ i ∈ Finset.Ico lo hi,f i := by
  have he:(SumLib.Zrange lo hi).toFinset=Finset.Ico lo hi := by
    ext i
    simp only[List.mem_toFinset,←SumLib.In_Zrange,Finset.mem_Ico]
  rw[←he,List.sum_toFinset f (SumLib.NoDup_Zrange lo hi),SumLib.sum_range_unfold]
  generalize SumLib.Zrange lo hi=xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only[List.foldr_cons,List.map_cons,List.sum_cons,ih]
theorem cast_sum (lo hi : Int) (f : Int → Int) : (SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) f:Real)=RSum lo hi (fun i=>(f i:Real)) := by
  rw[integer_sum_finset]
  exact map_sum (Int.castRingHom Real) f _
theorem spec_terms (s terms : List Int) (hp:PrettyTermTable s terms) :
    Spec s (RSum 1 (Zlength s+1) (fun len=>((Znth (len-1) terms 0:Int):Real)/(len:Real))) := by
  unfold Spec
  rw[triangle_reindex]
  unfold RSum
  apply Finset.sum_congr rfl
  intro len hlen
  have hl:1≤len ∧ len≤Zlength s := by have hh:=Finset.mem_Ico.mp hlen;omega
  dsimp only
  rw[hp.2 len hl]
  unfold PrettyTerm
  rw[cast_sum]
  unfold RSum
  rw[div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw[show i+len-1+1=i+len by omega,show i+len-1-i+1=len by omega]
  rw[div_eq_mul_inv]
theorem final_result (s terms : List Int) (hl:Zlength terms=Zlength s) (hp:PrettyTermPrefix s terms) : ∃ out,Spec s out ∧ PrettyTerms s terms out := by
  have ht:PrettyTermTable s terms := ⟨hl,by intro len hlen;exact hp len ⟨hlen.1,by omega⟩⟩
  exact ⟨_,spec_terms s terms ht,ht,rfl⟩
theorem twice_indices (n : Int) (hn:0≤n) : 2*SumLib.sum (fun i:Int=>0≤i ∧ i<n) id=n*(n-1) := by
  have h:∀ m:Nat,2*SumLib.sum (fun i:Int=>0≤i ∧ i<(m:Int)) id=(m:Int)*((m:Int)-1) := by
    intro m
    induction m with
    | zero =>
      change 2*SumLib.sum (fun i:Int=>0≤i ∧ i<0) id=0*(0-1)
      rw[SumLib.sum_Z_range_empty 0 0 id (by omega)]
      rfl
    | succ m ih =>
      rw[Nat.cast_succ,SumLib.sum_Z_range_extend_right 0 (m:Int) id (by omega)]
      dsimp only[id]
      nlinarith
  have hh:=h n.toNat
  rw[Int.toNat_of_nonneg hn] at hh
  exact hh
theorem totals_bounds (counts totals : List Int) (hl:Zlength totals≤Zlength counts)
    (hc:∀ k,0≤k ∧ k<Zlength counts → 0≤Znth k counts 0 ∧ Znth k counts 0≤k)
    (hp:PrefixCountTotals counts totals) : ∀ k,0≤k ∧ k<Zlength totals → 0≤Znth k totals 0 ∧ Znth k totals 0≤Z.div (k*(k+1)) 2 := by
  intro k hk
  rw[hp k hk]
  constructor
  · apply SumLib.sum_nonneg
    intro i hi
    exact (hc i ⟨hi.1,by omega⟩).1
  · have hb:SumLib.sum (fun i:Int=>0≤i ∧ i<k+1) (fun i=>Znth i counts 0)≤SumLib.sum (fun i:Int=>0≤i ∧ i<k+1) id := by
      apply SumLib.sum_le
      intro i hi
      exact (hc i ⟨hi.1,by omega⟩).2
    have he:=twice_indices (k+1) (by omega)
    rw[show k+1-1=k by omega] at he
    change _≤Int.fdiv (k*(k+1)) 2
    rw[Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    nlinarith[Int.ediv_add_emod (k*(k+1)) 2,Int.emod_nonneg (k*(k+1)) (by omega: (2:Int)≠0),Int.emod_lt_of_pos (k*(k+1)) (by omega: (0:Int)<2)]
theorem quotient_half (x : Int) (hx:0≤x) : Z.quot x 2=Z.div x 2 := by
  unfold Z.quot Z.div
  rw[Int.tdiv_eq_ediv_of_nonneg hx,Int.fdiv_eq_ediv_of_nonneg x (by omega)]
theorem totals_quot_bounds (counts totals : List Int) (hl:Zlength totals≤Zlength counts)
    (hc:∀ k,0≤k ∧ k<Zlength counts → 0≤Znth k counts 0 ∧ Znth k counts 0≤k)
    (hp:PrefixCountTotals counts totals) : ∀ k,0≤k ∧ k<Zlength totals → 0≤Znth k totals 0 ∧ Znth k totals 0≤Z.quot (k*(k+1)) 2 := by
  intro k hk
  rw[quotient_half _ (by nlinarith)]
  exact totals_bounds counts totals hl hc hp k hk
theorem replace_snoc (xs : List Int) (old v : Int) : replace_Znth (Zlength xs) v (xs++[old])=xs++[v] := by
  unfold replace_Znth Zlength
  change replace_nth xs.length (xs++[old]) v=xs++[v]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only[List.length_cons,List.cons_append,replace_nth,ih]
theorem triangular_bound (k : Int) (hk:0≤k ∧ k≤500000) : Z.quot (k*(k+1)) 2≤125000250000 := by
  unfold Z.quot
  rw[Int.tdiv_eq_ediv_of_nonneg (by nlinarith)]
  have hm:=Int.emod_nonneg (k*(k+1)) (by omega:(2:Int)≠0)
  have he:=Int.mul_ediv_add_emod (k*(k+1)) 2
  nlinarith
end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P070_509E_pretty_song_lib
