import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRect
import Mathlib.Data.List.Nodup
import Batteries.Data.List.Perm
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib
open AUXLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P
theorem fold_ones {A : Type} (xs : List A) : xs.foldr (fun _ (acc : Int)=>1+acc) 0=(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,List.length_cons,ih];omega

theorem card_bijection {A B : Type} (P : A→Prop) (Q : B→Prop) [SumLib.Finite P] [SumLib.Finite Q]
    (f : A→B) (g : B→A) (hf : ∀ x,P x → Q (f x)) (hg : ∀ y,Q y → P (g y))
    (hgf : ∀ x,P x → g (f x)=x) (hfg : ∀ y,Q y → f (g y)=y) :
    SumLib.sum P (fun _=>1)=SumLib.sum Q (fun _=>1) := by
  let xs:=SumLib.enum (P:=P)
  let ys:=SumLib.enum (P:=Q)
  have hnd : (xs.map f).Nodup := List.Nodup.map_on (fun x hx y hy he=>by
    have hx':= (SumLib.enum_ok x).mpr hx
    have hy':= (SumLib.enum_ok y).mpr hy
    rw [←hgf x hx',←hgf y hy',he]) SumLib.enum_nodup
  have hm : ∀ y,y∈xs.map f ↔ y∈ys := by
    intro y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      exact (SumLib.enum_ok _).mp (hf x ((SumLib.enum_ok x).mpr hx))
    · intro hy
      have hy':=(SumLib.enum_ok y).mpr hy
      exact List.mem_map.mpr ⟨g y,(SumLib.enum_ok _).mp (hg y hy'),hfg y hy'⟩
  have h1 := List.Subperm.length_le (List.subperm_of_subset hnd (fun y hy=>(hm y).mp hy))
  have h2 := List.Subperm.length_le (List.subperm_of_subset (show ys.Nodup from SumLib.enum_nodup) (fun y hy=>(hm y).mpr hy))
  unfold SumLib.sum
  rw [fold_ones,fold_ones]
  change (xs.length:Int)=(ys.length:Int)
  rw [List.length_map] at h1 h2
  omega
theorem card_ext {A : Type} (P Q : A→Prop) [SumLib.Finite P] [SumLib.Finite Q] (he : ∀ x,P x ↔ Q x) :
    SumLib.sum P (fun _=>1)=SumLib.sum Q (fun _=>1) :=
  card_bijection P Q id id (fun x=>(he x).mp) (fun x=>(he x).mpr) (fun _ _=>rfl) (fun _ _=>rfl)
theorem card_empty {A : Type} (P : A→Prop) [SumLib.Finite P] (he : ∀ x,¬P x) : SumLib.sum P (fun _=>1)=0 := by
  have hn : SumLib.enum (P:=P)=[] := by
    cases h:SumLib.enum (P:=P) with
    | nil => rfl
    | cons x xs =>
      have hx : x∈SumLib.enum (P:=P) := by rw[h];exact List.mem_cons_self
      exact False.elim (he x ((SumLib.enum_ok x).mpr hx))
  unfold SumLib.sum
  rw [hn]
  rfl
theorem fold_filter_ones {A : Type} (xs : List A) (P : A→Prop) :
    (xs.filter (fun x=>decide (P x))).foldr (fun _ (acc : Int)=>1+acc) 0=
      xs.foldr (fun x acc=>(if P x then 1 else 0)+acc) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x
    · simp only [List.filter_cons,h,decide_true,↓reduceIte,List.foldr_cons,ih]
    · simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]
theorem count_as_sum (lo hi : Int) (P : Int→Prop) :
    SumLib.sum (fun i : Int=>(lo≤i ∧ i<hi) ∧ P i) (fun _=>1)=
      SumLib.sum (fun i : Int=>lo≤i ∧ i<hi) (fun i=>if P i then 1 else 0) := by
  exact fold_filter_ones (SumLib.Zrange lo hi) P

noncomputable def RotationMatches (a b : List Int) (d score : Int) : Prop :=
  (0≤d ∧ d<Zlength a) ∧ score=SumLib.sum (fun i:Int=>(0≤i ∧ i<Zlength a) ∧ Znth i a 0=Znth ((i+d)%(Zlength a)) b 0) (fun _=>1)
def Pre (a b : List Int) : Prop := a.Perm (SumLib.Zrange 1 (Zlength a+1)) ∧ b.Perm (SumLib.Zrange 1 (Zlength b+1))
noncomputable def Spec (a b : List Int) (out : Int) : Prop :=
  (∃ d,RotationMatches a b d out) ∧ ∀ v,(∃ d,RotationMatches a b d v) → v≤out
def PositionTable (values table : List Int) (n : Int) : Prop :=
  Zlength values=n ∧ Zlength table=n+1 ∧
  (∀ i,0≤i ∧ i<n → (1≤Znth i values 0 ∧ Znth i values 0≤n) ∧ Znth (Znth i values 0) table 0=i) ∧
  ∀ v,1≤v ∧ v≤n → 0≤Znth v table 0 ∧ Znth v table 0<n
noncomputable def RotationTallyPrefix (pa pb : List Int) (n next : Int) (counts : List Int) : Prop :=
  Zlength counts=n ∧ (1≤next ∧ next≤n+1) ∧ ∀ s,0≤s ∧ s<n →
  Znth s counts 0=SumLib.sum (fun v:Int=>(1≤v ∧ v<next) ∧ (Znth v pa 0-Znth v pb 0)%n=s) (fun _=>1) ∧
  (0≤Znth s counts 0 ∧ Znth s counts 0≤next-1)
def CountPrefixMaximum (counts : List Int) (upto best : Int) : Prop :=
  (0≤upto ∧ upto≤Zlength counts) ∧ 0≤best ∧ (∀ s,0≤s ∧ s<upto → Znth s counts 0≤best) ∧
  (upto=0 → best=0) ∧ (0<upto → ∃ s,(0≤s ∧ s<upto) ∧ Znth s counts 0=best)

theorem in_nth (xs : List Int) (v : Int) (hv : v∈xs) : ∃ i,(0≤i ∧ i<Zlength xs) ∧ Znth i xs 0=v := by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hv
  refine ⟨i,?_,?_⟩
  · change 0≤(i:Int) ∧ (i:Int)<(xs.length:Int);omega
  · change xs[i]?.getD 0=v
    rw[List.getElem?_eq_getElem hi]
    exact he
theorem position_table (xs table : List Int) (n : Int) (hl : Zlength xs=n) (ht : Zlength table=n+1)
    (hp : xs.Perm (SumLib.Zrange 1 (n+1)))
    (hb : ∀ i,0≤i ∧ i<n → 1≤Znth i xs 0 ∧ Znth i xs 0≤n)
    (hi : ∀ i,0≤i ∧ i<n → Znth (Znth i xs 0) table 0=i) : PositionTable xs table n := by
  refine ⟨hl,ht,fun i h=>⟨hb i h,hi i h⟩,?_⟩
  intro v hv
  have hm : v∈xs := hp.mem_iff.mpr ((SumLib.In_Zrange 1 (n+1) v).mp (by omega))
  obtain ⟨i,hir,he⟩:=in_nth xs v hm
  rw[hl] at hir
  have hh:=hi i hir
  rw[he] at hh
  rw[hh]
  exact hir
theorem position_lookup (xs table : List Int) (n v : Int) (hp : xs.Perm (SumLib.Zrange 1 (n+1)))
    (h : PositionTable xs table n) (hv : 1≤v ∧ v≤n) : Znth (Znth v table 0) xs 0=v := by
  have hm : v∈xs := hp.mem_iff.mpr ((SumLib.In_Zrange 1 (n+1) v).mp (by omega))
  obtain ⟨i,hir,he⟩:=in_nth xs v hm
  rw[h.1] at hir
  have hh:=(h.2.2.1 i hir).2
  rw[he] at hh
  rw[hh,he]
theorem tally_initial (pa pb : List Int) (n : Int) (hn : 0≤n) : RotationTallyPrefix pa pb n 1 (List.replicate n.toNat 0) := by
  refine ⟨?_,by omega,?_⟩
  · change ((List.replicate n.toNat (0:Int)).length:Int)=n
    rw[List.length_replicate];exact Int.toNat_of_nonneg hn
  · intro s hs
    rw[Znth_repeat 0 n.toNat s]
    refine ⟨?_,by omega⟩
    symm;apply card_empty;intro v hv;omega
theorem tally_step (pa pb counts : List Int) (n v s : Int) (hv : v≤n) (hs : 0≤s ∧ s<n)
    (he : s=(Znth v pa 0-Znth v pb 0)%n) (h : RotationTallyPrefix pa pb n v counts) :
    RotationTallyPrefix pa pb n (v+1) (replace_Znth s (Znth s counts 0+1) counts) := by
  refine ⟨(Zlength_replace_Znth counts _ _).trans h.1,by have hh:=h.2.1;omega,?_⟩
  intro q hq
  have hq':=h.2.2 q hq
  have hv0:=h.2.1.1
  have hcount : SumLib.sum (fun w:Int=>(1≤w ∧ w<v+1) ∧ (Znth w pa 0-Znth w pb 0)%n=q) (fun _=>1)=
      Znth q counts 0+if (Znth v pa 0-Znth v pb 0)%n=q then 1 else 0 := by
    rw[count_as_sum,SumLib.sum_Z_range_extend_right 1 v _ hv0]
    have hh:=hq'.1
    rw[count_as_sum] at hh
    rw[←hh]
    by_cases hh : (Znth v pa 0-Znth v pb 0)%n=q <;> simp only [hh,↓reduceIte]
  by_cases hqs : q=s
  · subst q
    rw[Znth_replace_Znth_Same 0 counts s _ (by rw[h.1];exact hs)]
    rw[if_pos he.symm] at hcount
    exact ⟨hcount.symm,by have hh:=hq'.2;omega⟩
  · rw[Znth_replace_Znth_Diff 0 counts s q _ (by rw[h.1];exact hs) (by rw[h.1];exact hq) (Ne.symm hqs)]
    rw[if_neg (by omega),Int.add_zero] at hcount
    exact ⟨hcount.symm,by have hh:=hq'.2;omega⟩
theorem max_initial (counts : List Int) : CountPrefixMaximum counts 0 0 := by
  refine ⟨⟨by omega,Zlength_nonneg counts⟩,by omega,?_,fun _=>rfl,?_⟩
  · intro s hs;omega
  · intro hs;omega
theorem max_step_gt (counts : List Int) (s best : Int) (hs : s<Zlength counts)
    (h : CountPrefixMaximum counts s best) (hv : best<Znth s counts 0) : CountPrefixMaximum counts (s+1) (Znth s counts 0) := by
  refine ⟨by have hh:=h.1;omega,by have hh:=h.2.1;omega,?_,?_,?_⟩
  · intro q hq
    by_cases he : q=s
    · rw[he]
    · have hh:=h.2.2.1 q (by omega);omega
  · intro he;have hh:=h.1;omega
  · intro _;exact ⟨s,by have hh:=h.1;omega,rfl⟩
theorem max_step_le (counts : List Int) (s best : Int) (hs : s<Zlength counts)
    (h : CountPrefixMaximum counts s best) (hv : Znth s counts 0≤best) (hv0 : 0≤Znth s counts 0) : CountPrefixMaximum counts (s+1) best := by
  refine ⟨by have hh:=h.1;omega,h.2.1,?_,?_,?_⟩
  · intro q hq
    by_cases he : q=s
    · rw[he];exact hv
    · exact h.2.2.1 q (by omega)
  · intro he;have hh:=h.1;omega
  · intro hh
    by_cases he : s=0
    · have hb:=h.2.2.2.1 he
      exact ⟨s,by omega,by omega⟩
    · obtain ⟨q,hq,heq⟩:=h.2.2.2.2 (by have hh:=h.1;omega)
      exact ⟨q,by omega,heq⟩
theorem neg_mod_involution (n s : Int) (hs : 0≤s ∧ s<n) : (-((-s)%n))%n=s := by
  rw[←Int.zero_sub ((-s)%n)]
  rw[Int.sub_emod_emod,show (0:Int)-(-s)=s by omega,Int.emod_eq_of_lt hs.1 hs.2]
theorem mod_equiv (n i j s : Int) (hi : 0≤i ∧ i<n) (hj : 0≤j ∧ j<n) (hs : 0≤s ∧ s<n) :
    (i-j)%n=s ↔ j=(i+(-s)%n)%n := by
  rw[Int.add_emod_emod]
  change (i-j)%n=s ↔ j=(i-s)%n
  constructor
  · intro he
    rw[←he,Int.sub_emod_emod,show i-(i-j)=j by omega,Int.emod_eq_of_lt hj.1 hj.2]
  · intro he
    rw[he,Int.sub_emod_emod,show i-(i-s)=s by omega,Int.emod_eq_of_lt hs.1 hs.2]

theorem bucket_card (a b pa pb : List Int) (n s : Int) (hn : 0<n)
    (hpa : a.Perm (SumLib.Zrange 1 (n+1))) (hpb : b.Perm (SumLib.Zrange 1 (n+1)))
    (ha : PositionTable a pa n) (hb : PositionTable b pb n) (hs : 0≤s ∧ s<n) :
    SumLib.sum (fun i:Int=>(0≤i ∧ i<n) ∧ Znth i a 0=Znth ((i+(-s)%n)%n) b 0) (fun _=>1)=
      SumLib.sum (fun v:Int=>(1≤v ∧ v<n+1) ∧ (Znth v pa 0-Znth v pb 0)%n=s) (fun _=>1) := by
  apply card_bijection _ _ (fun i=>Znth i a 0) (fun v=>Znth v pa 0)
  · intro i hi
    have ha':=ha.2.2.1 i hi.1
    have hj : 0≤(i+(-s)%n)%n ∧ (i+(-s)%n)%n<n := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hn⟩
    have hb':=(hb.2.2.1 _ hj).2
    rw[←hi.2] at hb'
    refine ⟨by omega,?_⟩
    rw[ha'.2,hb']
    exact (mod_equiv n i _ s hi.1 hj hs).mpr rfl
  · intro v hv
    have hi:=ha.2.2.2 v (by omega)
    have hj:=hb.2.2.2 v (by omega)
    have ha':=position_lookup a pa n v hpa ha (by omega)
    have hb':=position_lookup b pb n v hpb hb (by omega)
    have he:=(mod_equiv n _ _ s hi hj hs).mp hv.2
    refine ⟨hi,?_⟩
    rw[←he,ha',hb']
  · intro i hi;exact (ha.2.2.1 i hi.1).2
  · intro v hv;exact position_lookup a pa n v hpa ha (by omega)
theorem tally_max_spec (a b pa pb : List Int) (n : Int) (counts : List Int) (best : Int)
    (hn : 1≤n) (hpre : Pre a b) (ha : PositionTable a pa n) (hb : PositionTable b pb n)
    (ht : RotationTallyPrefix pa pb n (n+1) counts) (hm : CountPrefixMaximum counts n best) : Spec a b best := by
  have hpa : a.Perm (SumLib.Zrange 1 (n+1)) := by have hh:=hpre.1;rw[ha.1] at hh;exact hh
  have hpb : b.Perm (SumLib.Zrange 1 (n+1)) := by have hh:=hpre.2;rw[hb.1] at hh;exact hh
  constructor
  · obtain ⟨s,hs,hbest⟩:=hm.2.2.2.2 (by omega)
    refine ⟨(-s)%n,?_,?_⟩
    · rw[ha.1];exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
    · rw[ha.1,bucket_card a b pa pb n s (by omega) hpa hpb ha hb hs]
      have hh:=(ht.2.2 s hs).1
      rw[hbest] at hh
      exact hh
  · rintro score ⟨d,hd,hscore⟩
    rw[ha.1] at hd hscore
    have hs : 0≤(-d)%n ∧ (-d)%n<n := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
    have hcard:=bucket_card a b pa pb n ((-d)%n) (by omega) hpa hpb ha hb hs
    rw[neg_mod_involution n d hd] at hcard
    rw[hscore,hcard,←(ht.2.2 _ hs).1]
    exact hm.2.2.1 _ hs

theorem nonnegative_rem (x n : Int) (hx : 0≤x) (hn : 0<n) : Z.rem x n=Z.modulo x n := by
  unfold Z.rem Z.modulo
  rw[Int.tmod_eq_emod_of_nonneg hx,Int.fmod_eq_emod_of_nonneg _ (by omega)]
theorem mod_shift (pa pb : List Int) (n v : Int) : (Znth v pa 0-Znth v pb 0+n)%n=(Znth v pa 0-Znth v pb 0)%n := Int.add_emod_right _ _

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib
