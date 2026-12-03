import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRect
import Mathlib.Data.List.Nodup
import Batteries.Data.List.Perm
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_lib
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
def dx (nx ny nz q : Int) : Int := Z.modulo (Z.div q (ny*nz)) nx
def dy (ny nz q : Int) : Int := Z.modulo (Z.div q nz) ny
def dz (nz q : Int) : Int := Z.modulo q nz
noncomputable def Spec (a b c d out : Int) : Prop :=
  out=SumLib.sum (fun q:Int=>(0≤q ∧ q<(b-a+1)*(c-b+1)*(d-c+1)) ∧
    a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q>c+dz (d-c+1) q) (fun _=>1)
noncomputable def TrianglePrefix (a b c d next total : Int) : Prop :=
  total=SumLib.sum (fun q:Int=>(0≤q ∧ q<(b-a+1)*(c-b+1)*(d-c+1)) ∧
    a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q>c+dz (d-c+1) q ∧
    a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q<next) (fun _=>1)
def TriangleContribution (a b c d s : Int) : Int :=
  max 0 (min b (s-b)-max a (s-c)+1)*max 0 (min d (s-1)-c+1)
theorem decode_native (nx ny nz q : Int) (hx : 0<nx) (hy : 0<ny) (hz : 0<nz) :
    dx nx ny nz q=(q/(ny*nz))%nx ∧ dy ny nz q=(q/nz)%ny ∧ dz nz q=q%nz := by
  unfold dx dy dz Z.div Z.modulo
  rw[Int.fdiv_eq_ediv_of_nonneg _ (by positivity),Int.fdiv_eq_ediv_of_nonneg _ (by omega),
    Int.fmod_eq_emod_of_nonneg _ (by omega),Int.fmod_eq_emod_of_nonneg _ (by omega),Int.fmod_eq_emod_of_nonneg _ (by omega)]
  exact ⟨rfl,rfl,rfl⟩
theorem decode_bounds (nx ny nz q : Int) (hx : 0<nx) (hy : 0<ny) (hz : 0<nz) :
    (0≤dx nx ny nz q ∧ dx nx ny nz q<nx) ∧ (0≤dy ny nz q ∧ dy ny nz q<ny) ∧ (0≤dz nz q ∧ dz nz q<nz) := by
  rcases decode_native nx ny nz q hx hy hz with ⟨h1,h2,h3⟩
  rw[h1,h2,h3]
  exact ⟨⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hx⟩,
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hy⟩,⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hz⟩⟩
theorem encode_decode (nx ny nz i j k : Int) (hx : 0<nx) (hy : 0<ny) (hz : 0<nz)
    (hi : 0≤i ∧ i<nx) (hj : 0≤j ∧ j<ny) (hk : 0≤k ∧ k<nz) :
    (0≤i*ny*nz+j*nz+k ∧ i*ny*nz+j*nz+k<nx*ny*nz) ∧
    dx nx ny nz (i*ny*nz+j*nz+k)=i ∧ dy ny nz (i*ny*nz+j*nz+k)=j ∧ dz nz (i*ny*nz+j*nz+k)=k := by
  have hjk : 0≤j*nz+k ∧ j*nz+k<ny*nz := by constructor <;> nlinarith
  have hnyz : 0<ny*nz := by positivity
  have hq : 0≤i*ny*nz+j*nz+k ∧ i*ny*nz+j*nz+k<nx*ny*nz := by constructor <;> nlinarith
  refine ⟨hq,?_⟩
  rcases decode_native nx ny nz (i*ny*nz+j*nz+k) hx hy hz with ⟨h1,h2,h3⟩
  rw[h1,h2,h3]
  have hd1 : (i*ny*nz+j*nz+k)/(ny*nz)=i := by
    rw[show i*ny*nz+j*nz+k=i*(ny*nz)+(j*nz+k) by ring,
      Int.mul_add_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt hjk.1 hjk.2,Int.add_zero]
  have hd2 : (i*ny*nz+j*nz+k)/nz=i*ny+j := by
    rw[show i*ny*nz+j*nz+k=(i*ny+j)*nz+k by ring,
      Int.mul_add_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt hk.1 hk.2,Int.add_zero]
  rw[hd1,hd2,Int.emod_eq_of_lt hi.1 hi.2,Int.mul_add_emod_self_right,Int.emod_eq_of_lt hj.1 hj.2]
  rw[show i*ny*nz+j*nz+k=(i*ny+j)*nz+k by ring,Int.mul_add_emod_self_right,Int.emod_eq_of_lt hk.1 hk.2]
  exact ⟨rfl,rfl,rfl⟩
theorem decode_encode (nx ny nz q : Int) (hx : 0<nx) (hy : 0<ny) (hz : 0<nz)
    (hq : 0≤q ∧ q<nx*ny*nz) : dx nx ny nz q*ny*nz+dy ny nz q*nz+dz nz q=q := by
  rcases decode_native nx ny nz q hx hy hz with ⟨h1,h2,h3⟩
  rw[h1,h2,h3]
  have hnyz : 0<ny*nz := by positivity
  have hd : 0≤q/(ny*nz) ∧ q/(ny*nz)<nx := by
    constructor
    · exact Int.ediv_nonneg hq.1 (by omega)
    · apply Int.ediv_lt_of_lt_mul (by omega);nlinarith[hq.2]
  rw[Int.emod_eq_of_lt hd.1 hd.2]
  have hddiv : (q/nz)/ny=q/(ny*nz) := by rw[Int.ediv_ediv (by omega),Int.mul_comm nz ny]
  have he1:=Int.emod_add_mul_ediv q nz
  have he2:=Int.emod_add_mul_ediv (q/nz) ny
  rw[hddiv] at he2
  nlinarith

theorem rect_card (xl xh yl yh : Int) (hx : xl≤xh) (hy : yl≤yh) :
    SumLib.sum (fun p:Int×Int=>(xl≤p.1 ∧ p.1<xh) ∧ (yl≤p.2 ∧ p.2<yh)) (fun _=>1)=(xh-xl)*(yh-yl) := by
  unfold SumLib.sum
  rw[fold_ones]
  change ((SumLib.Zrect xl xh yl yh).length:Int)=(xh-xl)*(yh-yl)
  unfold SumLib.Zrect
  have hf : ∀ xs:List Int,(xs.flatMap (fun x=>(SumLib.Zrange yl yh).map (fun y=>(x,y)))).length=xs.length*(SumLib.Zrange yl yh).length := by
    intro xs;induction xs with
    | nil => simp only[List.flatMap_nil,List.length_nil,Nat.zero_mul]
    | cons x xs ih => simp only[List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have hlen : ∀ (n:Nat) (lo:Int),(SumLib.Zrange_aux lo n).length=n := by
    intro n;induction n with
    | zero => intro lo;rfl
    | succ n ih => intro lo;exact congrArg Nat.succ (ih (lo+1))
  rw[hf,Nat.cast_mul]
  unfold SumLib.Zrange
  rw[hlen,hlen,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]

theorem prefix_initial (a b c d : Int) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) : TrianglePrefix a b c d (a+b) 0 := by
  unfold TrianglePrefix
  symm;apply card_empty
  intro q h
  have hd:=decode_bounds (b-a+1) (c-b+1) (d-c+1) q (by omega) (by omega) (by omega)
  omega

theorem prefix_complete (a b c d s total : Int) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (hs : b+c<s) (h : TrianglePrefix a b c d s total) : Spec a b c d total := by
  unfold TrianglePrefix at h
  unfold Spec
  rw[h]
  apply card_ext
  intro q
  have hd:=decode_bounds (b-a+1) (c-b+1) (d-c+1) q (by omega) (by omega) (by omega)
  constructor
  · intro hh;exact ⟨hh.1,hh.2.1⟩
  · intro hh;exact ⟨hh.1,hh.2,by omega⟩

theorem slice_card (a b c d s : Int) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) (hs : a+b≤s ∧ s≤b+c) :
    SumLib.sum (fun q:Int=>(0≤q ∧ q<(b-a+1)*(c-b+1)*(d-c+1)) ∧
      a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q>c+dz (d-c+1) q ∧
      a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q=s) (fun _=>1)=TriangleContribution a b c d s := by
  let nx:=b-a+1
  let ny:=c-b+1
  let nz:=d-c+1
  let xl:=max a (s-c)
  let xh:=min b (s-b)+1
  let zh:=max c (min d (s-1)+1)
  have hx : 0<nx := by dsimp[nx];omega
  have hy : 0<ny := by dsimp[ny];omega
  have hz : 0<nz := by dsimp[nz];omega
  have hxl : xl<xh := by dsimp[xl,xh];omega
  have hzh : c≤zh := by dsimp[zh];omega
  let P:=fun q:Int=>(0≤q ∧ q<nx*ny*nz) ∧ a+dx nx ny nz q+b+dy ny nz q>c+dz nz q ∧ a+dx nx ny nz q+b+dy ny nz q=s
  let Q:=fun p:Int×Int=>(xl≤p.1 ∧ p.1<xh) ∧ (c≤p.2 ∧ p.2<zh)
  let f:=fun q:Int=>(a+dx nx ny nz q,c+dz nz q)
  let g:=fun p:Int×Int=>(p.1-a)*ny*nz+(s-p.1-b)*nz+(p.2-c)
  have hcoords : ∀ p,Q p → (0≤p.1-a ∧ p.1-a<nx) ∧ (0≤s-p.1-b ∧ s-p.1-b<ny) ∧ (0≤p.2-c ∧ p.2-c<nz) ∧ p.2<s := by
    intro p hp
    dsimp[Q,xl,xh,zh] at hp
    dsimp[nx,ny,nz]
    omega
  have hg : ∀ p,Q p → P (g p) := by
    intro p hp
    have hc:=hcoords p hp
    rcases encode_decode nx ny nz (p.1-a) (s-p.1-b) (p.2-c) hx hy hz hc.1 hc.2.1 hc.2.2.1 with ⟨hqr,h1,h2,h3⟩
    change (0≤g p ∧ g p<nx*ny*nz) ∧ _
    refine ⟨hqr,?_⟩
    change a+dx nx ny nz (g p)+b+dy ny nz (g p)>c+dz nz (g p) ∧ a+dx nx ny nz (g p)+b+dy ny nz (g p)=s
    change dx nx ny nz (g p)=_ at h1
    change dy ny nz (g p)=_ at h2
    change dz nz (g p)=_ at h3
    rw[h1,h2,h3];omega
  have hbij : SumLib.sum P (fun _=>1)=SumLib.sum Q (fun _=>1) := by
    apply card_bijection P Q f g
    · intro q hq
      have hd:=decode_bounds nx ny nz q hx hy hz
      dsimp[P] at hq
      dsimp[Q,f,xl,xh,zh]
      dsimp only[nx,ny,nz] at hd hq ⊢
      omega
    · exact hg
    · intro q hq
      have he:=decode_encode nx ny nz q hx hy hz hq.1
      dsimp[g,f]
      have hh : s-(a+dx nx ny nz q)-b=dy ny nz q := by have hh:=hq.2.2;omega
      rw[hh,show a+dx nx ny nz q-a=dx nx ny nz q by omega,show c+dz nz q-c=dz nz q by omega]
      exact he
    · intro p hp
      have hc:=hcoords p hp
      rcases encode_decode nx ny nz (p.1-a) (s-p.1-b) (p.2-c) hx hy hz hc.1 hc.2.1 hc.2.2.1 with ⟨hqr,h1,h2,h3⟩
      dsimp[f,g]
      rw[h1,h3]
      apply Prod.ext <;> dsimp only <;> omega
  change SumLib.sum P (fun _=>1)=_
  rw[hbij]
  change SumLib.sum (fun p:Int×Int=>(xl≤p.1 ∧ p.1<xh) ∧ (c≤p.2 ∧ p.2<zh)) (fun _=>1)=_
  rw[rect_card xl xh c zh (by omega) hzh]
  unfold TriangleContribution
  have hxsize : xh-xl=max 0 (min b (s-b)-max a (s-c)+1) := by dsimp[xh,xl] at *;omega
  have hzsize : zh-c=max 0 (min d (s-1)-c+1) := by dsimp[zh];omega
  rw[hxsize,hzsize]

theorem prefix_step (a b c d s total : Int) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (hs : a+b≤s ∧ s≤b+c) (h : TrianglePrefix a b c d s total) :
    TrianglePrefix a b c d (s+1) (total+TriangleContribution a b c d s) := by
  unfold TrianglePrefix at h ⊢
  rw[h,←slice_card a b c d s hab hbc hcd hs]
  rw[count_as_sum,count_as_sum,count_as_sum,←SumLib.sum_add]
  apply SumLib.sum_ext
  intro q hq
  by_cases ht : a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q>c+dz (d-c+1) q
  · by_cases hl : a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q<s
    · have hn : a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q<s+1 := by omega
      have he : a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q≠s := by omega
      simp only[ht,hl,hn,he,true_and,↓reduceIte,Int.add_zero]
    · by_cases he : a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q=s
      · have hn : a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q<s+1 := by omega
        rw[if_neg (show ¬(_ ∧ _) from fun h=>hl h.2),if_pos ⟨ht,he⟩,if_pos ⟨ht,hn⟩]
        rfl
      · have hn : ¬a+dx (b-a+1) (c-b+1) (d-c+1) q+b+dy (c-b+1) (d-c+1) q<s+1 := by omega
        simp only[ht,hl,he,hn,true_and,↓reduceIte,Int.add_zero]
  · simp only[ht,false_and,↓reduceIte,Int.add_zero]

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_lib
