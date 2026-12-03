import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib
open AUXLib SumLib
set_option maxHeartbeats 600000
noncomputable local instance (P:Prop):Decidable P:=Classical.propDecidable P

def CandyTaken (sweet:Int → Prop) (friend remaining taken:Int):Prop:=
  (sweet friend ∧ ((remaining≥2 ∧ taken=2) ∨ (remaining=1 ∧ taken=1))) ∨
  (¬sweet friend ∧ remaining≥1 ∧ taken=1)
def CandyObservation (n l r k:Int) (sweet:Int → Prop):Prop:=
  (∀p,sweet p → 1≤p ∧ p≤n) ∧ ∃friends remaining taken:List Int,∃steps:Int,
  Zlength friends=steps ∧ Zlength remaining=steps+1 ∧ Zlength taken=steps ∧
  Znth 0 friends 0=l ∧ Znth 0 remaining 0=k ∧
  (∀i,0≤i ∧ i<steps → CandyTaken sweet (Znth i friends 0) (Znth i remaining 0) (Znth i taken 0) ∧
    Znth (i+1) remaining 0=Znth i remaining 0-Znth i taken 0 ∧
    (i+1<steps → Znth (i+1) friends 0=1+Znth i friends 0%n)) ∧
  Znth (steps-1) friends 0=r ∧ Znth steps remaining 0=0
noncomputable def SweetCount (n:Int) (sweet:Int → Prop):Int:=
  SumLib.sum (fun p:Int=>1≤p ∧ p<n+1) (fun p=>if sweet p then 1 else 0)
def Pre (n l r k:Int):Prop:=(1≤n ∧ n≤100000000000) ∧ (1≤k ∧ k≤100000000000) ∧ (1≤l ∧ l≤n) ∧ (1≤r ∧ r≤n)
noncomputable def Spec (n l r k out:Int):Prop:=
  (out= -1 ∧ ∀sweet,¬CandyObservation n l r k sweet) ∨
  (∃sweet,CandyObservation n l r k sweet ∧ SweetCount n sweet=out ∧
    ∀other,CandyObservation n l r k other → SweetCount n other≤out)
def QuotientBlock (k L R q:Int):Prop:=∀num,L≤num ∧ num≤R → q=(k-1)/num
def MaxResult (a b out:Int):Prop:=out=max a b
def MinResult (a b out:Int):Prop:=out=min a b
def CandyArithmeticCandidate (n x k num add:Int):Prop:=
  (n≤num ∧ num≤2*n) ∧ (add=0 ∨ add=1) ∧
  let h:=k-x+add-(k-1)/num*num
  (add≤h ∧ h≤x) ∧ h≤num-n ∧ num-n-h≤n-x
-- Search values are num-n; retain the original candidate together with its value.
def SearchBest (P:Int×Int → Prop) (n best:Int):Prop:=
  ((∃a,P a ∧ (∀b,P b → b.1-n≤a.1-n) ∧ a.1-n=best) ∧ -1≤best) ∨
  ((∀a,P a → a.1-n≤-1) ∧ -1=best)
def CandySearchPrefix (n x k upto best:Int):Prop:=
  SearchBest (fun a=>CandyArithmeticCandidate n x k a.1 a.2 ∧ a.1<upto) n best
def CandySearchBlock (n x k L R phase best:Int):Prop:=
  SearchBest (fun a=>CandyArithmeticCandidate n x k a.1 a.2 ∧
    (a.1<L ∨ ((L≤a.1 ∧ a.1≤R) ∧ a.2<phase))) n best
def CandyFeasibleInterval (n x k L R q add lo hi:Int):Prop:=
  ∀num,L≤num ∧ num≤R → (CandyArithmeticCandidate n x k num add ↔ lo≤num ∧ num≤hi)
def CandyArithmeticBest (n x k best:Int):Prop:=CandySearchPrefix n x k (2*n+1) best

def Position (n l i:Int):Int:=1+(l-1+i)%n

theorem position_bounds (n l i:Int) (hn:0<n):1≤Position n l i ∧ Position n l i≤n:=by
  unfold Position
  have hlo:=Int.emod_nonneg (l-1+i) (by omega :n≠0)
  have hhi:=Int.emod_lt_of_pos (l-1+i) hn
  omega

theorem position_zero (n l:Int) (hl:1≤l ∧ l≤n):Position n l 0=l:=by
  unfold Position
  rw[Int.add_zero,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem position_period (n l i:Int):Position n l (i+n)=Position n l i:=by
  unfold Position
  rw[←Int.add_assoc,Int.add_emod_right]

theorem position_multiple (n l i q:Int):Position n l (i+q*n)=Position n l i:=by
  unfold Position
  rw[←Int.add_assoc,Int.add_mul_emod_self_right]

theorem position_succ (n l i:Int):Position n l (i+1)=1+Position n l i%n:=by
  unfold Position
  congr 1
  have he:l-1+(i+1)=(l-1+i)+1:=by omega
  rw[he,Int.add_emod]
  conv_rhs=>rw[Int.add_comm,Int.add_emod,Int.emod_emod]


theorem best_iff (P:Int×Int → Prop) (n best:Int):SearchBest P n best ↔
    (∀a,P a → a.1-n≤best) ∧ -1≤best ∧ (best= -1 ∨ ∃a,P a ∧ a.1-n=best):=by
  constructor
  · intro h
    rcases h with ⟨⟨a,ha,hupper,he⟩,hdef⟩|⟨hupper,he⟩
    · exact ⟨by intro b hb;have:=hupper b hb;omega,hdef,Or.inr ⟨a,ha,he⟩⟩
    · exact ⟨by intro a ha;have:=hupper a ha;omega,by omega,Or.inl (by omega)⟩
  · rintro ⟨hupper,hdef,he|⟨a,ha,he⟩⟩
    · right;exact ⟨by intro a ha;have:=hupper a ha;omega,he.symm⟩
    · left;exact ⟨⟨a,ha,by intro b hb;have:=hupper b hb;omega,he⟩,hdef⟩

theorem best_ext (P Q:Int×Int → Prop) (n best:Int) (he:∀a,P a ↔ Q a)
    (hp:SearchBest P n best):SearchBest Q n best:=by
  rw[best_iff] at hp ⊢
  refine ⟨fun a ha=>hp.1 a ((he a).mpr ha),hp.2.1,?_⟩
  rcases hp.2.2 with h|⟨a,ha,hval⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,(he a).mp ha,hval⟩

theorem best_empty (P:Int×Int → Prop) (n:Int) (he:∀a,¬P a):SearchBest P n (-1):=by
  rw[best_iff];exact ⟨fun a ha=>(he a ha).elim,by omega,Or.inl rfl⟩

theorem best_bounds (P:Int×Int → Prop) (n best:Int) (hn:0≤n)
    (hp:SearchBest P n best) (hb:∀a,P a → a.1≤2*n):-1≤best ∧ best≤n:=by
  rw[best_iff] at hp
  refine ⟨hp.2.1,?_⟩
  rcases hp.2.2 with h|⟨a,ha,hval⟩
  · omega
  · have:=hb a ha;omega

theorem best_union (P Q:Int×Int → Prop) (n best value:Int) (hp:SearchBest P n best)
    (hq:∃a,Q a ∧ a.1-n=value) (hu:∀a,Q a → a.1-n≤value):
    SearchBest (fun a=>P a ∨ Q a) n (max best value):=by
  rw[best_iff] at hp ⊢
  have hb:best≤max best value:=le_max_left _ _
  have hv:value≤max best value:=le_max_right _ _
  refine ⟨?_,by omega,?_⟩
  · intro a ha;rcases ha with h|h
    · have:=hp.1 a h;omega
    · have:=hu a h;omega
  · by_cases he:best≤value
    · rcases hq with ⟨a,ha,hval⟩
      exact Or.inr ⟨a,Or.inr ha,by rw[max_eq_right he];exact hval⟩
    · rw[max_eq_left (by omega)]
      rcases hp.2.2 with h|⟨a,ha,hval⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,Or.inl ha,hval⟩

theorem prefix_init (n x k:Int):CandySearchPrefix n x k n (-1):=by
  apply best_empty
  intro a ha
  have hh:=ha.1.1
  omega

theorem prefix_phase0 (n x k L R best:Int) (hp:CandySearchPrefix n x k L best):
    CandySearchBlock n x k L R 0 best:=by
  apply best_ext _ _ n best _ hp
  intro a
  constructor
  · rintro ⟨hc,hL⟩;exact ⟨hc,Or.inl hL⟩
  · rintro ⟨hc,hL|⟨hI,ha⟩⟩
    · exact ⟨hc,hL⟩
    · have:=hc.2.1;omega

theorem phase2_prefix (n x k L R best:Int) (hLR:L≤R+1)
    (hp:CandySearchBlock n x k L R 2 best):CandySearchPrefix n x k (R+1) best:=by
  apply best_ext _ _ n best _ hp
  intro a
  constructor
  · rintro ⟨hc,hh⟩;exact ⟨hc,by rcases hh with h|h <;> omega⟩
  · rintro ⟨hc,hhi⟩
    refine ⟨hc,?_⟩
    by_cases hlo:a.1<L
    · exact Or.inl hlo
    · have:=hc.2.1;exact Or.inr ⟨by omega,by omega⟩

theorem block_skip (n x k L R phase best:Int) (hp:CandySearchBlock n x k L R phase best)
    (hno:∀num,L≤num ∧ num≤R → ¬CandyArithmeticCandidate n x k num phase):
    CandySearchBlock n x k L R (phase+1) best:=by
  apply best_ext _ _ n best _ hp
  intro a
  constructor
  · rintro ⟨hc,hL|⟨hi,hp⟩⟩
    · exact ⟨hc,Or.inl hL⟩
    · exact ⟨hc,Or.inr ⟨hi,by omega⟩⟩
  · rintro ⟨hc,hL|⟨hi,hp⟩⟩
    · exact ⟨hc,Or.inl hL⟩
    · by_cases he:a.2=phase
      · exact False.elim (hno a.1 hi (by rw[←he];exact hc))
      · exact ⟨hc,Or.inr ⟨hi,by omega⟩⟩

theorem block_update (n x k L R phase lo hi best:Int)
    (hL:L≤lo) (hR:hi≤R) (hfeas:CandyFeasibleInterval n x k L R 0 phase lo hi)
    (hp:CandySearchBlock n x k L R phase best) (hyes:lo≤hi):
    CandySearchBlock n x k L R (phase+1) (max best (hi-n)):=by
  let P:=fun a:Int×Int=>CandyArithmeticCandidate n x k a.1 a.2 ∧
    (a.1<L ∨ ((L≤a.1 ∧ a.1≤R) ∧ a.2<phase))
  let Q:=fun a:Int×Int=>CandyArithmeticCandidate n x k a.1 a.2 ∧ (L≤a.1 ∧ a.1≤R) ∧ a.2=phase
  have hq:∃a,Q a ∧ a.1-n=hi-n:=by
    refine ⟨(hi,phase),?_,rfl⟩
    exact ⟨(hfeas hi (by omega)).mpr (by omega),by omega,rfl⟩
  have hu:∀a,Q a → a.1-n≤hi-n:=by
    intro a ha
    have hc:CandyArithmeticCandidate n x k a.1 phase:=by rw[←ha.2.2];exact ha.1
    have hh:=(hfeas a.1 ha.2.1).mp hc
    omega
  have hb:=best_union P Q n best (hi-n) hp hq hu
  apply best_ext _ _ n _ _ hb
  intro a
  constructor
  · rintro (⟨hc,hL|⟨hI,hphase⟩⟩|⟨hc,hI,he⟩)
    · exact ⟨hc,Or.inl hL⟩
    · exact ⟨hc,Or.inr ⟨hI,by omega⟩⟩
    · exact ⟨hc,Or.inr ⟨hI,by omega⟩⟩
  · rintro ⟨hc,hL|⟨hI,hphase⟩⟩
    · exact Or.inl ⟨hc,Or.inl hL⟩
    · by_cases he:a.2=phase
      · exact Or.inr ⟨hc,hI,he⟩
      · exact Or.inl ⟨hc,Or.inr ⟨hI,by omega⟩⟩


theorem quotient_plateau (z L:Int) (hz:0≤z) (hL:0<L) (hq:0<z/L):
    L≤z/(z/L) ∧ ∀num,L≤num ∧ num≤z/(z/L) → z/L=z/num:=by
  have hmul:=Int.ediv_mul_le z (by omega :L≠0)
  have hlast:L≤z/(z/L):=(Int.le_ediv_iff_mul_le hq).mpr (by nlinarith)
  refine ⟨hlast,?_⟩
  intro num hn
  have hnpos:0<num:=by omega
  have hlo:z/L≤z/num:=(Int.le_ediv_iff_mul_le hnpos).mpr (by
    have hh:=(Int.le_ediv_iff_mul_le hq).mp hn.2
    nlinarith)
  have hzupper:z<(z/L+1)*L:=(Int.ediv_lt_iff_lt_mul hL).mp (by omega)
  have hhi:z/num<z/L+1:=(Int.ediv_lt_iff_lt_mul hnpos).mpr (by nlinarith)
  omega

theorem quotient_zero (k L R:Int) (hk:0≤k-1) (hL:0<L) (hq:(k-1)/L=0):QuotientBlock k L R 0:=by
  intro num hn
  have hlt:k-1<L:=by have hh:=(Int.ediv_lt_iff_lt_mul hL).mp (show (k-1)/L<1 by omega);omega
  exact (Int.ediv_eq_zero_of_lt hk (by omega)).symm

theorem ceil_characterization (a d r z:Int) (hd:0<d) (hlo:(r-1)*d<a) (hhi:a≤r*d):
    r≤z ↔ a≤d*z:=by
  constructor <;> intro h <;> nlinarith

theorem quot_upper_characterization (a d z:Int) (ha:0≤a) (hd:0<d):
    z≤Z.quot a d ↔ d*z≤a:=by
  change z≤Int.tdiv a d ↔ d*z≤a
  rw[Int.tdiv_eq_ediv_of_nonneg ha,Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> nlinarith

theorem candidate_inequalities (n x k L R q num add:Int) (hN:n≤L ∧ R≤2*n)
    (hnum:L≤num ∧ num≤R) (hadd:add=0 ∨ add=1) (hq:QuotientBlock k L R q):
    CandyArithmeticCandidate n x k num add ↔
      q*num≤k-x ∧ k-x+add-x≤q*num ∧ k-x+add+n≤(q+1)*num ∧ (q+1)*num≤k-x+add+2*n-x:=by
  unfold CandyArithmeticCandidate
  rw[←hq num hnum]
  constructor
  · rintro ⟨hni,hai,⟨hlo,hhi⟩,ha,hb⟩
    constructor;· nlinarith
    constructor;· nlinarith
    constructor <;> nlinarith
  · rintro ⟨ha,hb,hc,hd⟩
    refine ⟨by omega,hadd,⟨?_,?_⟩,?_,?_⟩ <;> nlinarith


noncomputable def RSum (lo hi:Int) (f:Int → Int):Int:=SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) f
noncomputable def SweetBit (sweet:Int → Prop) (p:Int):Int:=if sweet p then 1 else 0
noncomputable def VisitBit (n l:Int) (sweet:Int → Prop) (i:Int):Int:=SweetBit sweet (Position n l i)
noncomputable def VisitCount (n l:Int) (sweet:Int → Prop) (steps:Int):Int:=RSum 0 steps (VisitBit n l sweet)

theorem range_ext (lo hi:Int) (f g:Int → Int) (h:∀i,lo≤i ∧ i<hi → f i=g i):RSum lo hi f=RSum lo hi g:=sum_Z_range_ext _ _ _ _ h
theorem range_split (lo mid hi:Int) (f:Int → Int) (h:lo≤mid ∧ mid≤hi):
    RSum lo hi f=RSum lo mid f+RSum mid hi f:=sum_Z_range_split _ _ _ _ h
theorem range_shift (lo hi d:Int) (f:Int → Int):RSum (lo+d) (hi+d) f=RSum lo hi (fun i=>f (i+d)):=sum_Z_range_shift _ _ _ _
theorem range_snoc (lo hi:Int) (f:Int → Int) (h:lo≤hi):RSum lo (hi+1) f=RSum lo hi f+f hi:=sum_Z_range_extend_right _ _ _ h
theorem range_empty (lo hi:Int) (f:Int → Int) (h:hi≤lo):RSum lo hi f=0:=sum_Z_range_empty _ _ _ h

theorem bit_bounds (sweet:Int → Prop) (p:Int):0≤SweetBit sweet p ∧ SweetBit sweet p≤1:=by
  unfold SweetBit;split <;> omega

theorem position_first (n l i:Int) (hl:1≤l ∧ l≤n) (hi:0≤i ∧ i<n-l+1):Position n l i=l+i:=by
  unfold Position
  rw[Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem position_second (n l i:Int) (hl:1≤l ∧ l≤n) (hi:n-l+1≤i ∧ i<n):Position n l i=i-(n-l):=by
  unfold Position
  have he:l-1+i=(l-1+i-n)+n:=by omega
  rw[he,Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem one_cycle_count (n l:Int) (sweet:Int → Prop) (hl:1≤l ∧ l≤n):
    VisitCount n l sweet n=SweetCount n sweet:=by
  unfold VisitCount
  rw[range_split 0 (n-l+1) n _ (by omega)]
  have hfirst:RSum 0 (n-l+1) (VisitBit n l sweet)=RSum l (n+1) (SweetBit sweet):=by
    have hh:=range_shift 0 (n-l+1) l (SweetBit sweet)
    rw[Int.zero_add,show n-l+1+l=n+1 by omega] at hh
    rw[hh]
    apply range_ext
    intro i hi
    unfold VisitBit
    rw[position_first n l i hl hi,Int.add_comm l i]
  have hsecond:RSum (n-l+1) n (VisitBit n l sweet)=RSum 1 l (SweetBit sweet):=by
    have hh:=range_shift 1 l (n-l) (VisitBit n l sweet)
    rw[show 1+(n-l)=n-l+1 by omega,show l+(n-l)=n by omega] at hh
    rw[hh]
    apply range_ext
    intro i hi
    unfold VisitBit
    rw[position_second n l (i+(n-l)) hl (by omega),Int.add_sub_cancel]
  rw[hfirst,hsecond]
  change _=RSum 1 (n+1) (SweetBit sweet)
  rw[range_split 1 l (n+1) _ (by omega)]
  omega

theorem visit_bounds (n l steps:Int) (sweet:Int → Prop) (hs:0≤steps):
    0≤VisitCount n l sweet steps ∧ VisitCount n l sweet steps≤steps:=by
  have hh:=sum_Z_range_bounds 0 steps (VisitBit n l sweet) 0 1 hs (by intro i hi;exact bit_bounds sweet _)
  change (steps-0)*0≤VisitCount n l sweet steps ∧ VisitCount n l sweet steps≤(steps-0)*1 at hh
  omega

theorem prefix_count_bounds (n l x:Int) (sweet:Int → Prop) (hl:1≤l ∧ l≤n) (hx:0≤x ∧ x≤n):
    (0≤VisitCount n l sweet x ∧ VisitCount n l sweet x≤x) ∧
    VisitCount n l sweet x≤SweetCount n sweet ∧ SweetCount n sweet-VisitCount n l sweet x≤n-x:=by
  have hp:=visit_bounds n l x sweet hx.1
  have hs:SweetCount n sweet=VisitCount n l sweet x+RSum x n (VisitBit n l sweet):=by
    rw[←one_cycle_count n l sweet hl];exact range_split 0 x n _ (by omega)
  have ht:=sum_Z_range_bounds x n (VisitBit n l sweet) 0 1 hx.2 (by intro i hi;exact bit_bounds sweet _)
  change (n-x)*0≤RSum x n (VisitBit n l sweet) ∧ RSum x n (VisitBit n l sweet)≤(n-x)*1 at ht
  exact ⟨hp,by omega,by omega⟩

theorem visit_shift (n l q x:Int) (sweet:Int → Prop):
    RSum (q*n) (q*n+x) (VisitBit n l sweet)=VisitCount n l sweet x:=by
  have hh:=range_shift 0 x (q*n) (VisitBit n l sweet)
  rw[Int.zero_add,Int.add_comm x (q*n)] at hh
  rw[hh]
  apply range_ext
  intro i hi
  unfold VisitBit
  rw[position_multiple]

theorem cycles_count (n l q:Int) (sweet:Int → Prop) (hl:1≤l ∧ l≤n) (hq:0≤q):
    VisitCount n l sweet (q*n)=q*SweetCount n sweet:=by
  obtain ⟨q,rfl⟩:=Int.eq_ofNat_of_zero_le hq
  induction q with
  | zero=>
    simp only[Int.natCast_zero,Int.zero_mul]
    exact range_empty _ _ _ (by omega)
  | succ q ih=>
    have ih:=ih (by omega)
    change VisitCount n l sweet (((q:Int)+1)*n)=((q:Int)+1)*SweetCount n sweet
    have hsplit:=range_split 0 ((q:Int)*n) (((q:Int)+1)*n) (VisitBit n l sweet) (by constructor <;> nlinarith)
    change VisitCount n l sweet (((q:Int)+1)*n)=VisitCount n l sweet ((q:Int)*n)+_ at hsplit
    rw[hsplit,ih,show ((q:Int)+1)*n=(q:Int)*n+n by ring,visit_shift,one_cycle_count n l sweet hl]
    ring

theorem cycles_prefix (n l q x:Int) (sweet:Int → Prop) (hl:1≤l ∧ l≤n) (hq:0≤q) (hx:0≤x):
    VisitCount n l sweet (q*n+x)=q*SweetCount n sweet+VisitCount n l sweet x:=by
  have hs:=range_split 0 (q*n) (q*n+x) (VisitBit n l sweet) (by constructor <;> nlinarith)
  change VisitCount n l sweet (q*n+x)=VisitCount n l sweet (q*n)+_ at hs
  rw[hs,cycles_count n l q sweet hl hq,visit_shift]


theorem steps_positive (friends:List Int) (steps l:Int) (hl:1≤l) (hlen:Zlength friends=steps)
    (hfirst:Znth 0 friends 0=l):1≤steps:=by
  have hs:=Zlength_nonneg friends
  by_contra h
  have hzero:friends=[]:=by
    cases friends with
    | nil=>rfl
    | cons a xs=>
      change Int.ofNat (xs.length+1)=steps at hlen
      simp only[Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_one] at hlen
      omega
  subst friends
  change (0:Int)=l at hfirst
  omega

theorem friends_trace (n l steps:Int) (friends:List Int) (hl:1≤l ∧ l≤n)
    (hfirst:Znth 0 friends 0=l)
    (hnext:∀i,0≤i ∧ i+1<steps → Znth (i+1) friends 0=1+Znth i friends 0%n):
    ∀i,0≤i ∧ i<steps → Znth i friends 0=Position n l i:=by
  intro i hi
  obtain ⟨i,rfl⟩:=Int.eq_ofNat_of_zero_le hi.1
  induction i with
  | zero=>exact hfirst.trans (position_zero n l hl).symm
  | succ i ih=>
    change Znth ((i:Int)+1) friends 0=Position n l ((i:Int)+1)
    rw[hnext i (by omega),ih (by omega),position_succ]

theorem remaining_prefix (k steps:Int) (remaining taken:List Int) (hfirst:Znth 0 remaining 0=k)
    (hstep:∀i,0≤i ∧ i<steps → Znth (i+1) remaining 0=Znth i remaining 0-Znth i taken 0):
    ∀i,0≤i ∧ i≤steps → RSum 0 i (fun j=>Znth j taken 0)=k-Znth i remaining 0:=by
  intro i hi
  obtain ⟨i,rfl⟩:=Int.eq_ofNat_of_zero_le hi.1
  induction i with
  | zero=>
    change RSum 0 0 _=k-Znth 0 remaining 0
    rw[range_empty _ _ _ (by omega),hfirst];omega
  | succ i ih=>
    change RSum 0 ((i:Int)+1) _=k-Znth ((i:Int)+1) remaining 0
    rw[range_snoc 0 i _ (by omega),ih (by omega),hstep i (by omega)]
    omega

theorem taken_bounds (sweet:Int → Prop) (f r t:Int) (h:CandyTaken sweet f r t):
    1≤r ∧ 1≤t ∧ t≤2 ∧ t≤r:=by
  rcases h with ⟨hf,⟨hr,ht⟩|⟨hr,ht⟩⟩|⟨hf,hr,ht⟩ <;> omega

theorem taken_regular (sweet:Int → Prop) (f r t:Int) (h:CandyTaken sweet f r t)
    (hremain:1≤r-t):t=1+SweetBit sweet f:=by
  unfold SweetBit
  rcases h with ⟨hf,⟨hr,ht⟩|⟨hr,ht⟩⟩|⟨hf,hr,ht⟩
  · rw[if_pos hf];omega
  · omega
  · rw[if_neg hf];omega

theorem taken_last (sweet:Int → Prop) (f r t:Int) (h:CandyTaken sweet f r t):
    t=1+SweetBit sweet f-(if sweet f ∧ r=1 then 1 else 0):=by
  unfold SweetBit
  rcases h with ⟨hf,⟨hr,ht⟩|⟨hr,ht⟩⟩|⟨hf,hr,ht⟩
  · rw[if_pos hf,if_neg (by omega)];omega
  · rw[if_pos hf,if_pos ⟨hf,hr⟩];omega
  · rw[if_neg hf,if_neg (by rintro ⟨hh,_⟩;exact hf hh)];omega

theorem distance_endpoint (n l r x:Int) (hn:0<n) (hr:1≤r ∧ r≤n)
    (hx:x=(r-l+n)%n+1):Position n l (x-1)=r:=by
  unfold Position
  rw[hx]
  have he:l-1+((r-l+n)%n+1-1)=l-1+(r-l+n)%n:=by omega
  rw[he,Int.add_emod,Int.emod_emod,←Int.add_emod]
  rw[show l-1+(r-l+n)=r-1+n by omega,Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem steps_decompose (n l r x steps:Int) (hn:0<n) (hr:1≤r ∧ r≤n) (hx:1≤x ∧ x≤n)
    (hs:1≤steps) (hxd:x=(r-l+n)%n+1) (hend:Position n l (steps-1)=r):
    ∃q,0≤q ∧ steps=q*n+x:=by
  have he:=distance_endpoint n l r x hn hr hxd
  unfold Position at he hend
  have hmod:(steps-x)%n=0:=by
    rw[show steps-x=(l-1+(steps-1))-(l-1+(x-1)) by omega,Int.sub_emod]
    have hh:(l-1+(steps-1))%n=(l-1+(x-1))%n:=by omega
    rw[hh,Int.sub_self,Int.zero_emod]
  have hd:n∣steps-x:=Int.dvd_of_emod_eq_zero hmod
  obtain ⟨q,hq⟩:=hd
  refine ⟨q,?_,by nlinarith⟩
  by_contra h
  have hqneg:q≤-1:=by omega
  nlinarith


theorem taken_sum_formula (n l steps:Int) (sweet:Int → Prop) (friends remaining taken:List Int)
    (hs:1≤steps)
    (hrun:∀i,0≤i ∧ i<steps → CandyTaken sweet (Znth i friends 0) (Znth i remaining 0) (Znth i taken 0) ∧
      Znth (i+1) remaining 0=Znth i remaining 0-Znth i taken 0)
    (hf:∀i,0≤i ∧ i<steps → Znth i friends 0=Position n l i):
    RSum 0 steps (fun i=>Znth i taken 0)=steps+VisitCount n l sweet steps-
      (if sweet (Znth (steps-1) friends 0) ∧ Znth (steps-1) remaining 0=1 then 1 else 0):=by
  have hp:RSum 0 (steps-1) (fun i=>Znth i taken 0)=steps-1+VisitCount n l sweet (steps-1):=by
    calc
      _=RSum 0 (steps-1) (fun i=>1+VisitBit n l sweet i):=by
        apply range_ext
        intro i hi
        have ht:=hrun i (by omega)
        have hnext:=(taken_bounds sweet _ _ _ (hrun (i+1) (by omega)).1).1
        have he:=taken_regular sweet _ _ _ ht.1 (by omega)
        rw[hf i (by omega)] at he
        exact he
      _=steps-1+VisitCount n l sweet (steps-1):=by
        unfold RSum
        rw[sum_Z_range_add,sum_Z_range_const 0 (steps-1) 1 (by omega)]
        change (steps-1-0)*1+VisitCount n l sweet (steps-1)=_
        ring
  have hlast:=taken_last sweet _ _ _ (hrun (steps-1) (by omega)).1
  have hsum:=range_snoc 0 (steps-1) (fun i=>Znth i taken 0) (by omega)
  have hvisit:=range_snoc 0 (steps-1) (VisitBit n l sweet) (by omega)
  rw[Int.sub_add_cancel] at hsum hvisit
  change VisitCount n l sweet steps=VisitCount n l sweet (steps-1)+SweetBit sweet (Position n l (steps-1)) at hvisit
  rw[hf (steps-1) (by omega)] at hlast
  rw[hsum,hp,hf (steps-1) (by omega)]
  change steps-1+VisitCount n l sweet (steps-1)+Znth (steps-1) taken 0=steps+VisitCount n l sweet steps-(if sweet (Position n l (steps-1)) ∧ Znth (steps-1) remaining 0=1 then 1 else 0)
  rw[hlast,hvisit]
  ring

theorem observation_candidate (n l r x k:Int) (sweet:Int → Prop) (hn:0<n)
    (hl:1≤l ∧ l≤n) (hr:1≤r ∧ r≤n) (hx:1≤x ∧ x≤n)
    (hxd:x=(r-l+n)%n+1) (hobs:CandyObservation n l r k sweet):
    ∃add,CandyArithmeticCandidate n x k (n+SweetCount n sweet) add:=by
  obtain ⟨hbounded,friends,remaining,taken,steps,hfl,hrl,htl,hf0,hr0,hrun,hflast,hrlast⟩:=hobs
  have hs:=steps_positive friends steps l hl.1 hfl hf0
  have hf:=friends_trace n l steps friends hl hf0 (by intro i hi;exact (hrun i (by omega)).2.2 (by omega))
  have hend:Position n l (steps-1)=r:=by rw[←hf (steps-1) (by omega)];exact hflast
  obtain ⟨q,hq,hsteps⟩:=steps_decompose n l r x steps hn hr hx hs hxd hend
  let add:Int:=if sweet (Znth (steps-1) friends 0) ∧ Znth (steps-1) remaining 0=1 then 1 else 0
  have hadd:add=0 ∨ add=1:=by unfold add;split <;> omega
  have htotal:RSum 0 steps (fun i=>Znth i taken 0)=k:=by
    have hh:=remaining_prefix k steps remaining taken hr0 (by intro i hi;exact (hrun i hi).2.1) steps (by omega)
    rw[hrlast] at hh
    omega
  have hformula:=taken_sum_formula n l steps sweet friends remaining taken hs
    (by intro i hi;exact ⟨(hrun i hi).1,(hrun i hi).2.1⟩) hf
  change _=steps+VisitCount n l sweet steps-add at hformula
  have hcycles:VisitCount n l sweet steps=q*SweetCount n sweet+VisitCount n l sweet x:=by
    rw[hsteps];exact cycles_prefix n l q x sweet hl hq (by omega)
  have hcounts:=prefix_count_bounds n l x sweet hl (by omega)
  have hsize:0≤SweetCount n sweet ∧ SweetCount n sweet≤n:=by omega
  have hshort:add≤VisitCount n l sweet x:=by
    by_cases he:add=0
    · omega
    · have ha:add=1:=by omega
      have hspecial:sweet (Znth (steps-1) friends 0) ∧ Znth (steps-1) remaining 0=1:=by
        unfold add at ha
        split at ha
        · assumption
        · omega
      have hendx:=distance_endpoint n l r x hn hr hxd
      have hbit:VisitBit n l sweet (x-1)=1:=by
        unfold VisitBit SweetBit
        rw[hendx]
        exact if_pos (by rw[←hflast];exact hspecial.1)
      have hsx:=range_snoc 0 (x-1) (VisitBit n l sweet) (by omega)
      rw[Int.sub_add_cancel,hbit] at hsx
      change VisitCount n l sweet x=VisitCount n l sweet (x-1)+1 at hsx
      have hb:=visit_bounds n l (x-1) sweet (by omega)
      omega
  have hk:k=q*(n+SweetCount n sweet)+x+VisitCount n l sweet x-add:=by nlinarith only[htotal,hformula,hcycles,hsteps]
  have ha0:0≤add:=by omega
  have hquot:(k-1)/(n+SweetCount n sweet)=q:=by
    apply (Int.ediv_eq_iff_of_pos (by omega)).mpr
    constructor <;> nlinarith only[hk,hcounts.2.1,hshort,ha0,hx.1,hx.2]
  refine ⟨add,?_⟩
  unfold CandyArithmeticCandidate
  rw[hquot]
  refine ⟨by omega,hadd,⟨?_,?_⟩,?_,?_⟩ <;> omega


def CycleIndex (n l p:Int):Int:=(p-l+n)%n

theorem position_index (n l i:Int):CycleIndex n l (Position n l i)=i%n:=by
  unfold CycleIndex Position
  rw[show 1+(l-1+i)%n-l+n=(l-1+i)%n+(1-l+n) by omega]
  rw[Int.add_emod,Int.emod_emod,←Int.add_emod,show l-1+i+(1-l+n)=i+n by omega,Int.add_emod_right]

theorem index_position (n l p:Int) (hp:1≤p ∧ p≤n):Position n l (CycleIndex n l p)=p:=by
  unfold CycleIndex Position
  rw[Int.add_emod,Int.emod_emod,←Int.add_emod,show l-1+(p-l+n)=p-1+n by omega,
    Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

def Selected (x s h add i:Int):Prop:=
  (0≤i ∧ i<h-add) ∨ (add=1 ∧ i=x-1) ∨ (x≤i ∧ i<x+s-h)
def SelectedSweet (n l x s h add p:Int):Prop:=(1≤p ∧ p≤n) ∧ Selected x s h add (CycleIndex n l p)

theorem selected_visit (n l x s h add i:Int) (hn:0<n) (hi:0≤i ∧ i<n):
    VisitBit n l (SelectedSweet n l x s h add) i=(if Selected x s h add i then 1 else 0):=by
  unfold VisitBit SweetBit SelectedSweet
  rw[position_index,Int.emod_eq_of_lt hi.1 hi.2]
  have hh:=position_bounds n l i hn
  rw[and_iff_right hh]

theorem indicator_interval (lo hi bound:Int) (hlo:0≤lo ∧ lo≤hi) (hhi:hi≤bound):
    RSum 0 bound (fun i=>if lo≤i ∧ i<hi then 1 else 0)=hi-lo:=by
  rw[range_split 0 lo bound _ (by omega),range_split lo hi bound _ (by omega)]
  have hleft:RSum 0 lo (fun i=>if lo≤i ∧ i<hi then 1 else 0)=0:=by
    apply sum_Z_range_eq_zero
    intro i hi';rw[if_neg (by omega)]
  have hmiddle:RSum lo hi (fun i=>if lo≤i ∧ i<hi then 1 else 0)=hi-lo:=by
    have he:RSum lo hi (fun i=>if lo≤i ∧ i<hi then 1 else 0)=RSum lo hi (fun _=>1):=by
      apply range_ext;intro i hi';rw[if_pos hi']
    rw[he]
    have hh:=sum_Z_range_const lo hi 1 hlo.2
    change RSum lo hi (fun _=>1)=(hi-lo)*1 at hh
    omega
  have hright:RSum hi bound (fun i=>if lo≤i ∧ i<hi then 1 else 0)=0:=by
    apply sum_Z_range_eq_zero
    intro i hi';rw[if_neg (by omega)]
  rw[hleft,hmiddle,hright];omega

theorem selected_indicator (x s h add i:Int) (hx:1≤x) (hs:h≤s) (hh:add≤h ∧ h≤x)
    (ha:add=0 ∨ add=1):
    (if Selected x s h add i then (1:Int) else 0)=
      (if 0≤i ∧ i<h-add then 1 else 0)+
      add*(if x-1≤i ∧ i<x then 1 else 0)+(if x≤i ∧ i<x+s-h then 1 else 0):=by
  unfold Selected
  rcases ha with rfl|rfl <;> split_ifs <;> omega

theorem selected_count (n l x s h add bound:Int) (hn:0<n) (hx:1≤x ∧ x≤bound)
    (hb:bound≤n) (hh:add≤h ∧ h≤x) (hs:h≤s ∧ x+s-h≤bound) (ha:add=0 ∨ add=1):
    VisitCount n l (SelectedSweet n l x s h add) bound=s:=by
  have hadd:0≤add ∧ add≤1:=by omega
  have he:VisitCount n l (SelectedSweet n l x s h add) bound=
    RSum 0 bound (fun i=>(if 0≤i ∧ i<h-add then 1 else 0)+
      add*(if x-1≤i ∧ i<x then 1 else 0)+(if x≤i ∧ i<x+s-h then 1 else 0)):=by
    apply range_ext
    intro i hi
    rw[selected_visit n l x s h add i hn (by omega),selected_indicator x s h add i hx.1 hs.1 hh ha]
  rw[he]
  unfold RSum
  rw[sum_Z_range_add,sum_Z_range_add,sum_Z_range_factor_l]
  change RSum 0 bound (fun i=>if 0≤i ∧ i<h-add then 1 else 0)+
    add*RSum 0 bound (fun i=>if x-1≤i ∧ i<x then 1 else 0)+
    RSum 0 bound (fun i=>if x≤i ∧ i<x+s-h then 1 else 0)=s
  rw[indicator_interval 0 (h-add) bound (by omega) (by omega),
    indicator_interval (x-1) x bound (by omega) hx.2,
    indicator_interval x (x+s-h) bound (by omega) hs.2]
  ring

theorem selected_prefix (n l x s h add:Int) (hn:0<n) (hx:1≤x ∧ x≤n)
    (hh:add≤h ∧ h≤x) (hs:h≤s) (ha:add=0 ∨ add=1):
    VisitCount n l (SelectedSweet n l x s h add) x=h:=by
  have he:VisitCount n l (SelectedSweet n l x s h add) x=
      VisitCount n l (SelectedSweet n l x h h add) x:=by
    apply range_ext
    intro i hi
    rw[selected_visit n l x s h add i hn (by omega),selected_visit n l x h h add i hn (by omega)]
    have he:Selected x s h add i ↔ Selected x h h add i:=by unfold Selected;omega
    rw[he]
  rw[he]
  exact selected_count n l x h h add x hn (by omega) hx.2 hh (by omega) ha

theorem selected_last (n l x s h:Int) (hn:0<n) (hx:1≤x ∧ x≤n):
    VisitBit n l (SelectedSweet n l x s h 1) (x-1)=1:=by
  rw[selected_visit n l x s h 1 (x-1) hn (by omega)]
  exact if_pos (show Selected x s h 1 (x-1) from Or.inr (Or.inl ⟨rfl,rfl⟩))


noncomputable def Table (n:Int) (f:Int → Int):List Int:=List.ofFn (fun i:Fin n.toNat=>f i.val)

theorem table_length (n:Int) (f:Int → Int) (hn:0≤n):Zlength (Table n f)=n:=by
  change ((List.ofFn _).length:Int)=n
  rw[List.length_ofFn,Int.toNat_of_nonneg hn]

theorem table_read (n:Int) (f:Int → Int) (i:Int) (hi:0≤i ∧ i<n):Znth i (Table n f) 0=f i:=by
  unfold Table Znth
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw[List.length_ofFn];omega)]
  simp only[Option.getD_some,List.getElem_ofFn]
  congr 1
  omega

noncomputable def TakeAt (n l steps add:Int) (sweet:Int → Prop) (i:Int):Int:=
  1+VisitBit n l sweet i-(if i=steps-1 then add else 0)

theorem take_sum (n l steps add:Int) (sweet:Int → Prop) (hs:1≤steps):
    RSum 0 steps (TakeAt n l steps add sweet)=steps+VisitCount n l sweet steps-add:=by
  have hp:RSum 0 (steps-1) (TakeAt n l steps add sweet)=steps-1+VisitCount n l sweet (steps-1):=by
    have he:RSum 0 (steps-1) (TakeAt n l steps add sweet)=RSum 0 (steps-1) (fun i=>1+VisitBit n l sweet i):=by
      apply range_ext
      intro i hi
      unfold TakeAt;rw[if_neg (by omega),Int.sub_zero]
    rw[he]
    unfold RSum
    rw[sum_Z_range_add,sum_Z_range_const 0 (steps-1) 1 (by omega)]
    change (steps-1-0)*1+VisitCount n l sweet (steps-1)=_
    ring
  have hstep:=range_snoc 0 (steps-1) (TakeAt n l steps add sweet) (by omega)
  have hvisit:=range_snoc 0 (steps-1) (VisitBit n l sweet) (by omega)
  rw[Int.sub_add_cancel] at hstep hvisit
  rw[hstep,hp]
  change steps-1+VisitCount n l sweet (steps-1)+(1+VisitBit n l sweet (steps-1)-(if steps-1=steps-1 then add else 0))=_
  rw[if_pos rfl]
  change VisitCount n l sweet steps=VisitCount n l sweet (steps-1)+VisitBit n l sweet (steps-1) at hvisit
  rw[hvisit]
  ring

theorem take_bounds (n l steps add:Int) (sweet:Int → Prop) (ha:add=0 ∨ add=1)
    (hlast:add≤VisitBit n l sweet (steps-1)):
    ∀i,0≤i ∧ i<steps → 1≤TakeAt n l steps add sweet i ∧ TakeAt n l steps add sweet i≤2:=by
  intro i hi
  have hb:=bit_bounds sweet (Position n l i)
  change 0≤VisitBit n l sweet i ∧ VisitBit n l sweet i≤1 at hb
  unfold TakeAt
  split_ifs with he
  · subst i;omega
  · omega

theorem construct_observation (n l r k steps add:Int) (sweet:Int → Prop)
    (hl:1≤l ∧ l≤n) (hs:1≤steps) (hb:∀p,sweet p → 1≤p ∧ p≤n)
    (ha:add=0 ∨ add=1) (hend:Position n l (steps-1)=r)
    (hlast:add≤VisitBit n l sweet (steps-1)) (hk:k=steps+VisitCount n l sweet steps-add):
    CandyObservation n l r k sweet:=by
  let take:=TakeAt n l steps add sweet
  let remain:=fun i=>k-RSum 0 i take
  have ht:∀i,0≤i ∧ i<steps → 1≤take i ∧ take i≤2:=take_bounds n l steps add sweet ha hlast
  have htotal:RSum 0 steps take=k:=(take_sum n l steps add sweet hs).trans hk.symm
  have hremain (i:Int) (hi:0≤i ∧ i≤steps):remain i=RSum i steps take:=by
    have hsplit:=range_split 0 i steps take hi
    dsimp only[remain]
    omega
  have hremain_step (i:Int) (hi:0≤i ∧ i<steps):remain (i+1)=remain i-take i:=by
    dsimp only[remain]
    rw[range_snoc 0 i take hi.1];omega
  have hrem0:remain 0=k:=by dsimp only[remain];rw[range_empty _ _ _ (by omega)];omega
  have hremLast:remain steps=0:=by rw[hremain steps (by omega),range_empty _ _ _ (by omega)]
  have htrem (i:Int) (hi:0≤i ∧ i<steps):take i≤remain i:=by
    have hlo:=sum_Z_range_lower_bound (i+1) steps take 1 (by omega) (by intro j hj;exact (ht j (by omega)).1)
    change (steps-(i+1))*1≤RSum (i+1) steps take at hlo
    have hh:=hremain (i+1) (by omega)
    have hh':=hremain_step i hi
    omega
  have hlastremain:remain (steps-1)=take (steps-1):=by
    have hh:=hremain_step (steps-1) (by omega)
    rw[Int.sub_add_cancel,hremLast] at hh
    omega
  have hc (i:Int) (hi:0≤i ∧ i<steps):CandyTaken sweet (Position n l i) (remain i) (take i):=by
    have hr:=htrem i hi
    by_cases hsw:sweet (Position n l i)
    · left;refine ⟨hsw,?_⟩
      have hbit:VisitBit n l sweet i=1:=if_pos hsw
      by_cases he:i=steps-1
      · subst i
        rcases ha with he|he
        · have htval:take (steps-1)=2:=by dsimp only[take,TakeAt];rw[hbit,if_pos rfl,he];omega
          exact Or.inl ⟨by omega,htval⟩
        · have htval:take (steps-1)=1:=by dsimp only[take,TakeAt];rw[hbit,if_pos rfl,he];omega
          exact Or.inr ⟨by omega,htval⟩
      · have htval:take i=2:=by dsimp only[take,TakeAt];rw[hbit,if_neg he];omega
        exact Or.inl ⟨by omega,htval⟩
    · right;refine ⟨hsw,?_,?_⟩
      · have hh:=(ht i hi).1;omega
      · have hbit:VisitBit n l sweet i=0:=if_neg hsw
        dsimp only[take,TakeAt]
        rw[hbit]
        split_ifs with he
        · subst i
          have hadd:add=0:=by omega
          omega
        · omega
  refine ⟨hb,Table steps (Position n l),Table (steps+1) remain,Table steps take,steps,
    table_length _ _ (by omega),table_length _ _ (by omega),table_length _ _ (by omega),?_,?_,?_,?_,?_⟩
  · rw[table_read _ _ 0 (by omega),position_zero n l hl]
  · rw[table_read _ _ 0 (by omega),hrem0]
  · intro i hi
    rw[table_read _ _ i hi,table_read _ _ i (by omega),table_read _ _ i hi,table_read _ _ (i+1) (by omega)]
    refine ⟨hc i hi,hremain_step i hi,?_⟩
    intro hinext
    rw[table_read _ _ (i+1) (by omega),position_succ]
  · rw[table_read _ _ (steps-1) (by omega),hend]
  · rw[table_read _ _ steps (by omega),hremLast]


theorem candidate_observation (n l r x k num add:Int) (hn:0<n) (hl:1≤l ∧ l≤n)
    (hr:1≤r ∧ r≤n) (hx:1≤x ∧ x≤n) (hk:1≤k) (hxd:x=(r-l+n)%n+1)
    (hc:CandyArithmeticCandidate n x k num add):
    ∃sweet,CandyObservation n l r k sweet ∧ SweetCount n sweet=num-n:=by
  obtain ⟨hnum,hadd,hh,hhle,htail⟩:=hc
  let q:=(k-1)/num
  let s:=num-n
  let h:=k-x+add-q*num
  change (add≤h ∧ h≤x) at hh
  change h≤s at hhle
  change s-h≤n-x at htail
  have hq:0≤q:=Int.ediv_nonneg (by omega) (by omega)
  have hs:0≤s ∧ s≤n:=by dsimp only[s];omega
  let sweet:=SelectedSweet n l x s h add
  have hcount:SweetCount n sweet=s:=by
    rw[←one_cycle_count n l sweet hl]
    exact selected_count n l x s h add n hn hx (by omega) hh ⟨hhle,by omega⟩ hadd
  have hprefix:VisitCount n l sweet x=h:=selected_prefix n l x s h add hn hx hh hhle hadd
  let steps:=q*n+x
  have hsteps:1≤steps:=by
    have hp:0≤q*n:=mul_nonneg hq (by omega)
    dsimp only[steps];omega
  have hend:Position n l (steps-1)=r:=by
    dsimp only[steps]
    rw[show q*n+x-1=(x-1)+q*n by ring,position_multiple]
    exact distance_endpoint n l r x hn hr hxd
  have hlast:add≤VisitBit n l sweet (steps-1):=by
    have he:VisitBit n l sweet (steps-1)=VisitBit n l sweet (x-1):=by
      unfold VisitBit
      dsimp only[steps]
      rw[show q*n+x-1=(x-1)+q*n by ring,position_multiple]
    rw[he]
    rcases hadd with ha|ha
    · rw[ha];exact (bit_bounds sweet _).1
    · have ht:VisitBit n l sweet (x-1)=1:=by
        dsimp only[sweet]
        rw[ha];exact selected_last n l x s h hn hx
      omega
  have htotal:k=steps+VisitCount n l sweet steps-add:=by
    have hv:VisitCount n l sweet steps=q*s+h:=by
      dsimp only[steps]
      rw[cycles_prefix n l q x sweet hl hq (by omega),hcount,hprefix]
    rw[hv]
    dsimp only[steps,s,h]
    ring
  refine ⟨sweet,construct_observation n l r k steps add sweet hl hsteps (by intro p hp;exact hp.1) hadd hend hlast htotal,?_⟩
  exact hcount

theorem best_spec (n l r x k best:Int) (hn:0<n) (hl:1≤l ∧ l≤n)
    (hr:1≤r ∧ r≤n) (hx:1≤x ∧ x≤n) (hk:1≤k) (hxd:x=(r-l+n)%n+1)
    (hbest:CandyArithmeticBest n x k best):Spec n l r k best:=by
  have hb:= (best_iff (fun a=>CandyArithmeticCandidate n x k a.1 a.2 ∧ a.1<2*n+1) n best).mp hbest
  have hupper:∀sweet,CandyObservation n l r k sweet → SweetCount n sweet≤best:=by
    intro sweet ho
    obtain ⟨add,hc⟩:=observation_candidate n l r x k sweet hn hl hr hx hxd ho
    have hm:=hb.1 (n+SweetCount n sweet,add) ⟨hc,by have hh:=hc.1;omega⟩
    change n+SweetCount n sweet-n≤best at hm
    omega
  rcases hb.2.2 with he|⟨a,⟨hc,hbound⟩,hvalue⟩
  · left;refine ⟨he,?_⟩
    intro sweet ho
    have hu:=hupper sweet ho
    have hc:0≤SweetCount n sweet:=by
      rw[←one_cycle_count n l sweet hl];exact (visit_bounds n l n sweet (by omega)).1
    omega
  · right
    obtain ⟨sweet,ho,hcount⟩:=candidate_observation n l r x k a.1 a.2 hn hl hr hx hk hxd hc
    exact ⟨sweet,ho,by omega,hupper⟩


theorem quot_nonnegative (a b:Int) (ha:0≤a) (hb:0<b):0≤Z.quot a b ∧ Z.quot a b≤a:=by
  change 0≤Int.tdiv a b ∧ Int.tdiv a b≤a
  rw[Int.tdiv_eq_ediv_of_nonneg ha]
  exact ⟨Int.ediv_nonneg ha (by omega),Int.ediv_le_self b ha⟩

theorem ceil_positive (a b:Int) (ha:0<a) (hb:0<b):
    (Z.quot (a+b-1) b-1)*b<a ∧ a≤Z.quot (a+b-1) b*b:=by
  have hr:=Z.rem_bound_pos_pos (a+b-1) b hb (by omega)
  have he:=Z.quot_rem (a+b-1) b (by omega)
  constructor <;> nlinarith only[hr.1,hr.2,he]

theorem ceil_nonpositive (a b:Int) (ha:a≤0) (hb:0<b):
    (Z.quot a b-1)*b<a ∧ a≤Z.quot a b*b:=by
  have hr:=Z.rem_bound_pos_neg a b hb ha
  have he:=Z.quot_rem a b (by omega)
  constructor <;> nlinarith only[hr.1,hr.2,he]

theorem positive_block_numerator (n x k L R q:Int) (hn:0<n) (hx:x≤n)
    (hL:n≤L ∧ L≤R) (hq:0<q) (hblock:QuotientBlock k L R q):0≤k-x:=by
  have he:=hblock L (by omega)
  have hh:1≤(k-1)/L:=by omega
  have hl:=(Int.le_ediv_iff_mul_le (show 0<L by omega)).mp hh
  omega

theorem feasible_positive (n x k L R q add cl cr lo hi:Int)
    (hn:0<n) (hx:1≤x ∧ x≤n) (hk:1≤k) (hL:n≤L ∧ L≤R ∧ R≤2*n)
    (hq:0<q) (ha:add=0 ∨ add=1) (hblock:QuotientBlock k L R q)
    (hcl:(cl-1)*q<k-x+add-x ∧ k-x+add-x≤cl*q)
    (hcr:(cr-1)*(q+1)<k-x+add+n ∧ k-x+add+n≤cr*(q+1))
    (hlo:lo=max (max L cl) cr)
    (hhi:hi=min (min R (Z.quot (k-x) q)) (Z.quot (k-x+add+2*n-x) (q+1))):
    CandyFeasibleInterval n x k L R q add lo hi:=by
  have hnum:=positive_block_numerator n x k L R q hn hx.2 ⟨hL.1,hL.2.1⟩ hq hblock
  have hnum2:0≤k-x+add+2*n-x:=by omega
  intro num hb
  rw[candidate_inequalities n x k L R q num add ⟨hL.1,hL.2.2⟩ hb ha hblock]
  rw[hlo,hhi,max_le_iff,max_le_iff,le_min_iff,le_min_iff,
    ceil_characterization _ q cl num hq hcl.1 hcl.2,
    ceil_characterization _ (q+1) cr num (by omega) hcr.1 hcr.2,
    quot_upper_characterization _ q num hnum hq,
    quot_upper_characterization _ (q+1) num hnum2 (by omega)]
  omega

theorem feasible_zero (n x k L R add cr lo hi:Int)
    (hn:0<n) (hx:1≤x ∧ x≤n) (hk:1≤k) (hL:n≤L ∧ L≤R ∧ R≤2*n)
    (ha:add=0 ∨ add=1) (hblock:QuotientBlock k L R 0)
    (hc:add≤k-x+add ∧ k-x+add≤x)
    (hcr:cr-1<k-x+add+n ∧ k-x+add+n≤cr)
    (hlo:lo=max L cr) (hhi:hi=min R (Z.quot (k-x+add+2*n-x) 1)):
    CandyFeasibleInterval n x k L R 0 add lo hi:=by
  intro num hb
  rw[candidate_inequalities n x k L R 0 num add ⟨hL.1,hL.2.2⟩ hb ha hblock]
  rw[hlo,hhi,max_le_iff,le_min_iff,quot_upper_characterization _ 1 num (by omega) (by omega)]
  omega

theorem block_empty_interval (n x k L R q add lo hi best:Int)
    (hfeas:CandyFeasibleInterval n x k L R q add lo hi) (hp:CandySearchBlock n x k L R add best)
    (hno:hi<lo):CandySearchBlock n x k L R (add+1) best:=by
  apply block_skip n x k L R add best hp
  intro num hn hc
  have hh:=(hfeas num hn).mp hc
  omega

theorem block_value_bounds (n x k L R phase best:Int) (hn:0≤n) (hp:CandySearchBlock n x k L R phase best):
    -1≤best ∧ best≤n:=by
  apply best_bounds _ n best hn hp
  intro a ha
  exact ha.1.1.2

theorem block_zero_impossible (n x k L R add best:Int) (hp:CandySearchBlock n x k L R add best)
    (hq:QuotientBlock k L R 0) (hbad:k-x+add<add ∨ x<k-x+add):
    CandySearchBlock n x k L R (add+1) best:=by
  apply block_skip n x k L R add best hp
  intro num hn hc
  have he:=hq num hn
  unfold CandyArithmeticCandidate at hc
  rw[←he] at hc
  rcases hc with ⟨hnum,ha,hh,h1,h2⟩
  simp only[Int.zero_mul,Int.sub_zero] at hh
  omega


theorem ceil_range (a d r cap:Int) (hc:0≤cap) (ha:-cap≤a ∧ a≤cap) (hd:1≤d)
    (hr:(r-1)*d<a ∧ a≤r*d):-cap≤r ∧ r≤cap:=by
  constructor
  · by_contra h
    have hneg:r≤0:=by omega
    have hp:=mul_nonpos_of_nonpos_of_nonneg hneg (show 0≤d-1 by omega)
    nlinarith only[ha.1,hr.2,hp,h]
  · apply (ceil_characterization a d r cap (by omega) hr.1 hr.2).mpr
    have hp:=mul_nonneg hc (show 0≤d-1 by omega)
    nlinarith only[ha.2,hp]

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib
