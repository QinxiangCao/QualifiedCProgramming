import SimpleC.SL.LeanPrinterPrelude
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.GCD
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib
open AUXLib
namespace Load
export SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib (range_len range_at)
end Load
namespace Geo
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib (nth_mem mem_index)
end Geo

def GcdFold (xs:List Int) : Int := xs.foldr (fun a b=>(Int.gcd a b:Int)) 0
def IsPositiveGcd (d:Int) (xs:List Int) : Prop := 0<d ∧ xs≠[] ∧ d=GcdFold xs
def GcdArray (r c:Int) (g:List (List Int)) (b:List Int) : Prop :=
  Zlength b=r+c ∧ (∀i,0≤i ∧ i<r→IsPositiveGcd (Znth i b 0) (Znth i g [])) ∧
  (∀j,0≤j ∧ j<c→IsPositiveGcd (Znth (r+j) b 0) (g.map (fun row=>Znth j row 0)))
def DiverseMatrix (r c:Int) (g:List (List Int)) : Prop :=
  Zlength g=r ∧ Forall (fun row=>Zlength row=c) g ∧
  Forall (Forall (fun x=>1≤x ∧ x≤1000000000)) g ∧ ∃b,GcdArray r c g b ∧ b.Nodup
def Magnitude (r c:Int) (g:List (List Int)) (mag:Int) : Prop :=
  ∃b,GcdArray r c g b ∧ mag∈b ∧ ∀x,x∈b→x≤mag
def Pre (_r _c:Int) : Prop := True
def Spec (r c:Int) (out:Option (List (List Int))) : Prop :=
  (out=none ∧ ¬∃g,DiverseMatrix r c g) ∨ ∃g mag,out=some g ∧ DiverseMatrix r c g ∧ Magnitude r c g mag ∧
    (∃g',DiverseMatrix r c g' ∧ Magnitude r c g' mag) ∧ ∀m',(∃g',DiverseMatrix r c g' ∧ Magnitude r c g' m')→mag≤m'
def ConstructionIndices (n:Int) : List Int := SumLib.Zrange 0 n
def ConstructionCell (r c i j:Int) : Int := if r=1 then j+2 else (c+i+1)*(j+1)
def ConstructionMatrix (r c:Int) : List (List Int) := (ConstructionIndices r).map (fun i=>(ConstructionIndices c).map (fun j=>ConstructionCell r c i j))
def StagedConstructionCell (r c i j frontier:Int) : Option Int := if i*c+j<frontier then some (ConstructionCell r c i j) else none
def StagedConstructionRow (r c i frontier:Int) : List (Option Int) := (ConstructionIndices c).map (fun j=>StagedConstructionCell r c i j frontier)
def StagedConstruction (r c frontier:Int) : List (List (Option Int)) := (ConstructionIndices r).map (fun i=>StagedConstructionRow r c i frontier)
def ConstructionPrefix (r c:Int) (rows:List (List (Option Int))) (frontier:Int) : Prop := rows=StagedConstruction r c frontier

theorem indices_length (n:Int) (hn:0≤n) : Zlength (ConstructionIndices n)=n := Load.range_len n hn
theorem indices_read (n i:Int) (hi:0≤i ∧ i<n) : Znth i (ConstructionIndices n) 0=i := Load.range_at n i hi

theorem mapped_length {α:Type} (n:Int) (f:Int→α) (hn:0≤n) : Zlength ((ConstructionIndices n).map f)=n := by
  have he:Zlength ((ConstructionIndices n).map f)=Zlength (ConstructionIndices n) := ListLib.Zlength_map f _
  rw[he,indices_length n hn]
theorem mapped_read {α:Type} (n:Int) (f:Int→α) (i:Int) (d:α) (hi:0≤i ∧ i<n) : Znth i ((ConstructionIndices n).map f) d=f i := by
  have he:Znth i ((ConstructionIndices n).map f) d=f (Znth i (ConstructionIndices n) 0) := ListLib.Znth_map f _ i 0 d (by change 0≤i ∧ i<Zlength (ConstructionIndices n);rw[indices_length n (by omega)];exact hi)
  rw[he,indices_read n i hi]

theorem list_ext {α:Type} (a b:List α) (d:α) (hl:Zlength a=Zlength b)
    (he:∀i,0≤i ∧ i<Zlength a→Znth i a d=Znth i b d) : a=b := by
  exact (ListLib.list_eq_ext a b d).mpr ⟨hl,he⟩

theorem all_index {α:Type} (p:α→Prop) (xs:List α) (d:α) : Forall p xs ↔ ∀i,0≤i ∧ i<Zlength xs→p (Znth i xs d) := Forall_Znth p d xs

theorem gcd_nonneg (xs:List Int) : 0≤GcdFold xs := by
  cases xs with
  | nil => exact le_refl 0
  | cons x xs => exact Int.natCast_nonneg _

theorem gcd_dvd (xs:List Int) (x:Int) (hx:x∈xs) : GcdFold xs ∣ x := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    simp only[List.mem_cons] at hx
    rcases hx with he|hx
    · subst x;exact Int.gcd_dvd_left a (GcdFold xs)
    · exact dvd_trans (Int.gcd_dvd_right a (GcdFold xs)) (ih hx)

theorem dvd_gcd (xs:List Int) (d:Int) (hd:∀x,x∈xs→d∣x) : d∣GcdFold xs := by
  induction xs with
  | nil => exact dvd_zero d
  | cons a xs ih => exact Int.dvd_coe_gcd (hd a (List.mem_cons_self ..)) (ih (fun x hx=>hd x (List.mem_cons_of_mem _ hx)))

theorem gcd_of_element (xs:List Int) (d:Int) (hn:0≤d) (hd:d∈xs) (hdiv:∀x,x∈xs→d∣x) : GcdFold xs=d :=
  Int.dvd_antisymm (gcd_nonneg xs) hn (gcd_dvd xs d hd) (dvd_gcd xs d hdiv)

theorem gcd_of_neighbors (xs:List Int) (d t:Int) (hn:0≤d)
    (h1:d*t∈xs) (h2:d*(t+1)∈xs) (hdiv:∀x,x∈xs→d∣x) : GcdFold xs=d := by
  apply Int.dvd_antisymm (gcd_nonneg xs) hn _ (dvd_gcd xs d hdiv)
  have hh:=dvd_sub (gcd_dvd xs _ h2) (gcd_dvd xs _ h1)
  have he:d*(t+1)-d*t=d := by ring
  rw[he] at hh
  exact hh

theorem indices_mem (n i:Int) (hn:0≤n) : i∈ConstructionIndices n ↔ 0≤i ∧ i<n := by
  constructor
  · intro hh
    rcases Geo.mem_index (ConstructionIndices n) i hh with ⟨j,hj,he⟩
    rw[indices_length n hn] at hj
    rw[indices_read n j hj] at he
    omega
  · intro hi
    have hh:=Geo.nth_mem (ConstructionIndices n) i (by rw[indices_length n hn];exact hi)
    rw[indices_read n i hi] at hh
    exact hh

theorem mapped_member {α:Type} (n:Int) (f:Int→α) (i:Int) (hi:0≤i ∧ i<n) : f i∈(ConstructionIndices n).map f :=
  List.mem_map.mpr ⟨i,(indices_mem n i (by omega)).mpr hi,rfl⟩

theorem mapped_cases {α:Type} (n:Int) (f:Int→α) (x:α) (_d:α) (hn:0≤n)
    (hx:x∈(ConstructionIndices n).map f) : ∃i,(0≤i ∧ i<n) ∧ x=f i := by
  rcases List.mem_map.mp hx with ⟨i,hi,he⟩
  exact ⟨i,(indices_mem n i hn).mp hi,he.symm⟩

theorem matrix_length (r c:Int) (hr:0≤r) : Zlength (ConstructionMatrix r c)=r := mapped_length r _ hr

theorem matrix_row (r c i:Int) (hi:0≤i ∧ i<r) :
    Znth i (ConstructionMatrix r c) []=(ConstructionIndices c).map (fun j=>ConstructionCell r c i j) := mapped_read r _ i [] hi

theorem matrix_column (r c j:Int) (hr:0≤r) (hj:0≤j ∧ j<c) :
    (ConstructionMatrix r c).map (fun row=>Znth j row 0)=(ConstructionIndices r).map (fun i=>ConstructionCell r c i j) := by
  unfold ConstructionMatrix
  rw[List.map_map]
  apply List.map_congr_left
  intro i _
  exact mapped_read c _ j 0 hj

theorem row_gcd_many (r c i:Int) (hr:2≤r) (hc:1≤c) (hi:0≤i ∧ i<r) :
    GcdFold ((ConstructionIndices c).map (fun j=>ConstructionCell r c i j))=c+i+1 := by
  have hdef:∀j,ConstructionCell r c i j=(c+i+1)*(j+1) := fun j=>if_neg (by omega)
  simp only[hdef]
  apply gcd_of_element _ (c+i+1) (by omega)
  · have hh:=mapped_member c (fun j=>(c+i+1)*(j+1)) 0 ⟨by omega,by omega⟩
    simpa only[Int.zero_add,Int.mul_one] using hh
  · intro x hx
    rcases mapped_cases c (fun j=>(c+i+1)*(j+1)) x 0 (by omega) hx with ⟨j,hj,he⟩
    rw[he];exact dvd_mul_right _ _

theorem row_gcd_one (c:Int) (hc:2≤c) :
    GcdFold ((ConstructionIndices c).map (fun j=>ConstructionCell 1 c 0 j))=1 := by
  simp only[ConstructionCell,if_true]
  apply gcd_of_neighbors _ 1 2 (by omega)
  · exact mapped_member c (fun j=>j+2) 0 ⟨by omega,by omega⟩
  · exact mapped_member c (fun j=>j+2) 1 ⟨by omega,by omega⟩
  · intro x _;exact one_dvd x

theorem column_gcd_many (r c j:Int) (hr:2≤r) (hc:1≤c) (hj:0≤j ∧ j<c) :
    GcdFold ((ConstructionMatrix r c).map (fun row=>Znth j row 0))=j+1 := by
  rw[matrix_column r c j (by omega) hj]
  have hdef:∀i,ConstructionCell r c i j=(j+1)*(c+i+1) := by
    intro i;unfold ConstructionCell;rw[if_neg (by omega)];ring
  simp only[hdef]
  apply gcd_of_neighbors _ (j+1) (c+1) (by omega)
  · have hh:=mapped_member r (fun i=>(j+1)*(c+i+1)) 0 ⟨by omega,by omega⟩
    simpa only[Int.add_zero] using hh
  · have hh:=mapped_member r (fun i=>(j+1)*(c+i+1)) 1 ⟨by omega,by omega⟩
    exact hh
  · intro x hx
    rcases mapped_cases r (fun i=>(j+1)*(c+i+1)) x 0 (by omega) hx with ⟨i,hi,he⟩
    rw[he];exact dvd_mul_right _ _

theorem column_gcd_one (c j:Int) (hj:0≤j ∧ j<c) :
    GcdFold ((ConstructionMatrix 1 c).map (fun row=>Znth j row 0))=j+2 := by
  rw[matrix_column 1 c j (by omega) hj]
  change (Int.gcd (j+2) 0:Int)=j+2
  rw[Int.gcd_zero]
  exact (Int.eq_natAbs_of_nonneg (by omega : 0≤j+2)).symm

def ConstructionDivisor (r c i:Int) : Int := if r=1 then i+1 else if i<r then c+i+1 else i-r+1
def ConstructionDivisors (r c:Int) : List Int := (ConstructionIndices (r+c)).map (ConstructionDivisor r c)

theorem divisor_bounds (r c i:Int) (hr:1≤r) (hc:1≤c) (hi:0≤i ∧ i<r+c) :
    1≤ConstructionDivisor r c i ∧ ConstructionDivisor r c i≤r+c := by
  unfold ConstructionDivisor
  split_ifs <;> omega

theorem divisors_array (r c:Int) (hr:1≤r) (hc:1≤c) (hne:r≠1 ∨ c≠1) :
    GcdArray r c (ConstructionMatrix r c) (ConstructionDivisors r c) := by
  refine ⟨mapped_length (r+c) _ (by omega),?_,?_⟩
  · intro i hi
    have hb:=divisor_bounds r c i hr hc (by omega)
    have he:Znth i (ConstructionDivisors r c) 0=ConstructionDivisor r c i := mapped_read _ _ i 0 (by omega)
    rw[he,matrix_row r c i hi]
    refine ⟨by omega,?_,?_⟩
    · intro he
      have hl:=mapped_length c (fun j=>ConstructionCell r c i j) (by omega)
      rw[he] at hl;change (0:Int)=c at hl;omega
    · by_cases h:r=1
      · have hi0:i=0 := by omega
        have hc2:2≤c := by rcases hne with hne|hne <;> omega
        subst r;subst i
        rw[row_gcd_one c hc2]
        rfl
      · rw[row_gcd_many r c i (by omega) hc hi]
        simp only[ConstructionDivisor,if_neg h,if_pos hi.2]
  · intro j hj
    have he:Znth (r+j) (ConstructionDivisors r c) 0=ConstructionDivisor r c (r+j) := mapped_read _ _ (r+j) 0 (by omega)
    rw[he]
    have hb:=divisor_bounds r c (r+j) hr hc (by omega)
    refine ⟨by omega,?_,?_⟩
    · intro he
      have hl:Zlength ((ConstructionMatrix r c).map (fun row=>Znth j row 0))=r := (ListLib.Zlength_map _ _).trans (matrix_length r c (by omega))
      rw[he] at hl;change (0:Int)=r at hl;omega
    · by_cases h:r=1
      · subst r;rw[column_gcd_one c j hj]
        unfold ConstructionDivisor;rw[if_pos rfl];omega
      · rw[column_gcd_many r c j (by omega) hc hj]
        unfold ConstructionDivisor;rw[if_neg h,if_neg (by omega)];omega

theorem divisors_nodup (r c:Int) (hr:1≤r) (hc:1≤c) : (ConstructionDivisors r c).Nodup := by
  apply (SumLib.NoDup_Zrange 0 (r+c)).map_on
  intro i hi j hj he
  have hi':=(indices_mem (r+c) i (by omega)).mp hi
  have hj':=(indices_mem (r+c) j (by omega)).mp hj
  unfold ConstructionDivisor at he
  split_ifs at he <;> omega

theorem matrix_shape_bounds (r c:Int) (hr:1≤r ∧ r≤500) (hc:1≤c ∧ c≤500) :
    Zlength (ConstructionMatrix r c)=r ∧ Forall (fun row=>Zlength row=c) (ConstructionMatrix r c) ∧
    Forall (Forall (fun x=>1≤x ∧ x≤1000000000)) (ConstructionMatrix r c) := by
  refine ⟨matrix_length r c (by omega),?_,?_⟩
  · apply (all_index _ _ []).mpr
    intro i hi
    rw[matrix_length r c (by omega)] at hi
    rw[matrix_row r c i hi]
    exact mapped_length c _ (by omega)
  · apply (all_index _ _ []).mpr
    intro i hi
    rw[matrix_length r c (by omega)] at hi
    rw[matrix_row r c i hi]
    apply (all_index _ _ 0).mpr
    intro j hj
    rw[mapped_length c _ (by omega)] at hj
    rw[mapped_read c _ j 0 hj]
    unfold ConstructionCell
    split_ifs
    · omega
    · constructor <;> nlinarith [mul_nonneg (show 0≤c+i by omega) (show 0≤j by omega), mul_nonneg (show 0≤1000-(c+i+1) by omega) (show 0≤j+1 by omega),mul_nonneg (show 0≤500-(j+1) by omega) (show 0≤c+i+1 by omega)]

theorem matrix_diverse (r c:Int) (hr:1≤r ∧ r≤500) (hc:1≤c ∧ c≤500) (hne:r≠1 ∨ c≠1) :
    DiverseMatrix r c (ConstructionMatrix r c) := by
  have hs:=matrix_shape_bounds r c hr hc
  exact ⟨hs.1,hs.2.1,hs.2.2,ConstructionDivisors r c,divisors_array r c hr.1 hc.1 hne,divisors_nodup r c hr.1 hc.1⟩

theorem matrix_magnitude (r c:Int) (hr:1≤r) (hc:1≤c) (hne:r≠1 ∨ c≠1) :
    Magnitude r c (ConstructionMatrix r c) (r+c) := by
  refine ⟨ConstructionDivisors r c,divisors_array r c hr hc hne,?_,?_⟩
  · by_cases h:r=1
    · have hh:=mapped_member (r+c) (ConstructionDivisor r c) (r+c-1) (by omega)
      unfold ConstructionDivisor at hh
      rw[if_pos h] at hh
      simpa only[Int.sub_add_cancel] using hh
    · have hh:=mapped_member (r+c) (ConstructionDivisor r c) (r-1) (by omega)
      unfold ConstructionDivisor at hh
      rw[if_neg h,if_pos (by omega),show c+(r-1)+1=r+c by omega] at hh
      exact hh
  · intro x hx
    rcases mapped_cases (r+c) (ConstructionDivisor r c) x 0 (by omega) hx with ⟨i,hi,he⟩
    rw[he];exact (divisor_bounds r c i hr hc hi).2

theorem gcd_array_unique (r c:Int) (g:List (List Int)) (b1 b2:List Int)
    (hr:0≤r) (hc:0≤c) (h1:GcdArray r c g b1) (h2:GcdArray r c g b2) : b1=b2 := by
  apply list_ext b1 b2 0 (h1.1.trans h2.1.symm)
  intro i hi
  rw[h1.1] at hi
  by_cases h:i<r
  · exact (h1.2.1 i ⟨hi.1,h⟩).2.2.trans (h2.2.1 i ⟨hi.1,h⟩).2.2.symm
  · have he:r+(i-r)=i := by omega
    have hh:0≤i-r ∧ i-r<c := by omega
    have hfirst:=h1.2.2 (i-r) hh
    have hsecond:=h2.2.2 (i-r) hh
    rw[he] at hfirst hsecond
    exact hfirst.2.2.trans hsecond.2.2.symm

theorem array_positive (r c:Int) (g:List (List Int)) (b:List Int) (h:GcdArray r c g b) :
    ∀x,x∈b→0<x := by
  intro x hx
  rcases Geo.mem_index b x hx with ⟨i,hi,he⟩
  rw[h.1] at hi
  rw[←he]
  by_cases hb:i<r
  · exact (h.2.1 i ⟨hi.1,hb⟩).1
  · have hh:=h.2.2 (i-r) (by omega)
    rw[show r+(i-r)=i by omega] at hh
    exact hh.1

theorem distinct_positive_bound (b:List Int) (mag:Int) (hn:b.Nodup) (hm:0≤mag)
    (hb:∀x,x∈b→1≤x ∧ x≤mag) : Zlength b≤mag := by
  have hsub:b.toFinset⊆Finset.Icc 1 mag := by
    intro x hx
    exact Finset.mem_Icc.mpr (hb x (List.mem_toFinset.mp hx))
  have hcard:=Finset.card_le_card hsub
  rw[List.toFinset_card_of_nodup hn,Int.card_Icc] at hcard
  change (b.length:Int)≤mag
  omega

theorem magnitude_lower (r c:Int) (g:List (List Int)) (mag:Int) (hr:1≤r) (hc:1≤c)
    (hd:DiverseMatrix r c g) (hm:Magnitude r c g mag) : r+c≤mag := by
  rcases hd.2.2.2 with ⟨b,hb,hnd⟩
  rcases hm with ⟨bm,hm,hmem,hmax⟩
  have he:=gcd_array_unique r c g b bm (by omega) (by omega) hb hm
  subst bm
  have hp:=array_positive r c g b hb
  have hmag:=hp mag hmem
  have hbound:=distinct_positive_bound b mag hnd (by omega) (fun x hx=>⟨by have hh:=hp x hx;omega,hmax x hx⟩)
  rw[hb.1] at hbound
  exact hbound

theorem matrix_spec (r c:Int) (hr:1≤r ∧ r≤500) (hc:1≤c ∧ c≤500) (hne:r≠1 ∨ c≠1) :
    Spec r c (some (ConstructionMatrix r c)) := by
  have hd:=matrix_diverse r c hr hc hne
  have hm:=matrix_magnitude r c hr.1 hc.1 hne
  refine Or.inr ⟨ConstructionMatrix r c,r+c,rfl,hd,hm,⟨_,hd,hm⟩,?_⟩
  rintro m' ⟨g',hd',hm'⟩
  exact magnitude_lower r c g' m' hr.1 hc.1 hd' hm'

theorem one_by_one_impossible : ¬∃g,DiverseMatrix 1 1 g := by
  rintro ⟨g,hglen,hrows,hbounds,b,hb,hnd⟩
  have hgl:g.length=1 := by change (g.length:Int)=1 at hglen;omega
  obtain ⟨row,rfl⟩:=List.length_eq_one_iff.mp hgl
  have hr:Zlength row=1 := (Forall.iff_forall_mem.mp hrows) row (List.mem_cons_self ..)
  have hrl:row.length=1 := by change (row.length:Int)=1 at hr;omega
  obtain ⟨x,rfl⟩:=List.length_eq_one_iff.mp hrl
  have h0:=hb.2.1 0 (by omega)
  have h1:=hb.2.2 0 (by omega)
  change IsPositiveGcd (Znth 0 b 0) [x] at h0
  change IsPositiveGcd (Znth 1 b 0) [x] at h1
  have he:Znth 0 b 0=Znth 1 b 0 := h0.2.2.trans h1.2.2.symm
  have hbl:b.length=2 := by have hh:=hb.1;change (b.length:Int)=1+1 at hh;omega
  have hget:b[0]'(by omega)=b[1]'(by omega) := by
    change b.getD 0 0=b.getD 1 0 at he
    simpa only[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show 0<b.length by omega),List.getElem?_eq_getElem (show 1<b.length by omega),Option.getD_some] using he
  have := (List.nodup_iff_injective_get.mp hnd) (a₁:=⟨0,by omega⟩) (a₂:=⟨1,by omega⟩) hget
  have hbad := congrArg Fin.val this
  change (0:Nat)=1 at hbad
  omega

theorem one_by_one_spec : Spec 1 1 none := Or.inl ⟨rfl,one_by_one_impossible⟩

theorem staged_length (r c f:Int) (hr:0≤r) : Zlength (StagedConstruction r c f)=r := mapped_length r _ hr
theorem staged_row_length (r c i f:Int) (hc:0≤c) : Zlength (StagedConstructionRow r c i f)=c := mapped_length c _ hc
theorem staged_row (r c i f:Int) (d:List (Option Int)) (hi:0≤i ∧ i<r) :
    Znth i (StagedConstruction r c f) d=StagedConstructionRow r c i f := mapped_read r _ i d hi
theorem staged_cell (r c i j f:Int) (hj:0≤j ∧ j<c) :
    Znth j (StagedConstructionRow r c i f) none=StagedConstructionCell r c i j f := mapped_read c _ j none hj

theorem flat_injective (c i j x y:Int) (hj:0≤j ∧ j<c) (hy:0≤y ∧ y<c)
    (he:x*c+y=i*c+j) : x=i ∧ y=j := by
  have hc:0<c := by omega
  have hi:x=i := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · nlinarith [mul_nonneg (show 0≤i-x-1 by omega) (show 0≤c by omega)]
    · nlinarith [mul_nonneg (show 0≤x-i-1 by omega) (show 0≤c by omega)]
  constructor
  · exact hi
  · rw[hi] at he;omega

theorem staged_step (r c i j:Int) (hi:0≤i ∧ i<r) (hj:0≤j ∧ j<c) :
    replace_Znth i (replace_Znth j (some (ConstructionCell r c i j))
      (Znth i (StagedConstruction r c (i*c+j)) [])) (StagedConstruction r c (i*c+j))=
      StagedConstruction r c (i*c+j+1) := by
  let f:=i*c+j
  have hrow:=staged_row r c i f [] hi
  have hlen:=staged_length r c f (by omega)
  rw[hrow]
  apply list_ext _ _ []
  · rw[Zlength_replace_Znth,staged_length r c (f+1) (by omega),hlen]
  · intro x hx
    rw[Zlength_replace_Znth,hlen] at hx
    by_cases hxi:x=i
    · subst x
      rw[Znth_replace_Znth_Same [] _ i _ (by rw[hlen];exact hi),staged_row r c i (f+1) [] hi]
      apply list_ext _ _ none
      · rw[Zlength_replace_Znth,staged_row_length r c i f (by omega),staged_row_length r c i (f+1) (by omega)]
      · intro y hy
        rw[Zlength_replace_Znth,staged_row_length r c i f (by omega)] at hy
        by_cases hyj:y=j
        · subst y
          rw[Znth_replace_Znth_Same none _ j _ (by rw[staged_row_length r c i f (by omega)];exact hj),staged_cell r c i j (f+1) hj]
          unfold StagedConstructionCell
          rw[if_pos (by dsimp only[f];omega)]
        · rw[Znth_replace_Znth_Diff none _ j y _ (by rw[staged_row_length r c i f (by omega)];exact hj) (by rw[staged_row_length r c i f (by omega)];exact hy) (Ne.symm hyj),staged_cell r c i y f hy,staged_cell r c i y (f+1) hy]
          unfold StagedConstructionCell
          have hne:i*c+y≠f := by dsimp only[f];omega
          by_cases ht:i*c+y<f
          · rw[if_pos ht,if_pos (by omega)]
          · rw[if_neg ht,if_neg (by omega)]
    · rw[Znth_replace_Znth_Diff [] _ i x _ (by rw[hlen];exact hi) (by rw[hlen];exact hx) (Ne.symm hxi),staged_row r c x f [] hx,staged_row r c x (f+1) [] hx]
      apply list_ext _ _ none
      · rw[staged_row_length r c x f (by omega),staged_row_length r c x (f+1) (by omega)]
      · intro y hy
        rw[staged_row_length r c x f (by omega)] at hy
        rw[staged_cell r c x y f hy,staged_cell r c x y (f+1) hy]
        have hne:x*c+y≠f := fun he=>hxi (flat_injective c i j x y hj hy he).1
        unfold StagedConstructionCell
        by_cases ht:x*c+y<f
        · rw[if_pos ht,if_pos (by omega)]
        · rw[if_neg ht,if_neg (by omega)]

theorem single_row_step (c j:Int) (rows:List (List (Option Int))) (d:List (Option Int))
    (hj:1≤j ∧ j≤c) (hp:ConstructionPrefix 1 c rows (j-1)) :
    ConstructionPrefix 1 c [replace_Znth (j-1) (some (j+1)) (Znth 0 rows d)] j := by
  subst rows
  have hh:=staged_step 1 c 0 (j-1) (by omega) (by omega)
  simp only[Int.zero_mul,Int.zero_add,Int.sub_add_cancel] at hh
  have hc:ConstructionCell 1 c 0 (j-1)=j+1 := by unfold ConstructionCell;rw[if_pos rfl];omega
  rw[hc,staged_row 1 c 0 (j-1) [] (by omega)] at hh
  have hsingle:StagedConstruction 1 c (j-1)=[StagedConstructionRow 1 c 0 (j-1)] := rfl
  rw[hsingle] at hh
  change [replace_Znth (j-1) (some (j+1)) (StagedConstructionRow 1 c 0 (j-1))]=StagedConstruction 1 c j at hh
  change [replace_Znth (j-1) (some (j+1)) (Znth 0 (StagedConstruction 1 c (j-1)) d)]=_
  rw[staged_row 1 c 0 (j-1) d (by omega)]
  exact hh

theorem multirow_step (r c i j:Int) (rows:List (List (Option Int))) (d:List (Option Int))
    (hr:2≤r) (hc:1≤c) (hi:1≤i ∧ i≤r) (hj:1≤j ∧ j≤c)
    (hp:ConstructionPrefix r c rows ((i-1)*c+(j-1))) :
    ConstructionPrefix r c (replace_Znth (i-1) (replace_Znth (j-1) (some ((c+i)*j)) (Znth (i-1) rows d)) rows) ((i-1)*c+j) := by
  subst rows
  have hh:=staged_step r c (i-1) (j-1) (by omega) (by omega)
  have hcell:ConstructionCell r c (i-1) (j-1)=(c+i)*j := by
    unfold ConstructionCell;rw[if_neg (by omega)];ring
  rw[hcell,staged_row r c (i-1) ((i-1)*c+(j-1)) [] (by omega)] at hh
  change replace_Znth _ _ _=StagedConstruction r c ((i-1)*c+j)
  rw[staged_row r c (i-1) ((i-1)*c+(j-1)) d (by omega)]
  convert hh using 1 <;> congr 1 <;> ring

theorem prefix_complete (r c:Int) (rows:List (List (Option Int))) (hr:1≤r) (hc:1≤c)
    (hp:ConstructionPrefix r c rows (r*c)) : rows=(ConstructionMatrix r c).map (List.map some) := by
  subst rows
  unfold StagedConstruction ConstructionMatrix
  rw[List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi':=(indices_mem r i (by omega)).mp hi
  unfold StagedConstructionRow
  dsimp only[Function.comp_apply]
  rw[List.map_map]
  apply List.map_congr_left
  intro j hj
  have hj':=(indices_mem c j (by omega)).mp hj
  unfold StagedConstructionCell
  rw[if_pos (by nlinarith [mul_nonneg (show 0≤r-i-1 by omega) (show 0≤c by omega)])]
  rfl

theorem range_aux_length (n:Nat) (lo:Int) : (SumLib.Zrange_aux lo n).length=n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => change (SumLib.Zrange_aux (lo+1) n).length+1=n+1;rw[ih]

theorem indices_natlength (n:Int) : (ConstructionIndices n).length=n.toNat := by
  unfold ConstructionIndices SumLib.Zrange
  rw[Int.sub_zero,range_aux_length]

theorem staged_row_zero (r c i:Int) (hi:0≤i) : StagedConstructionRow r c i 0=List.replicate c.toNat none := by
  unfold StagedConstructionRow
  have he:(ConstructionIndices c).map (fun _=> (none:Option Int))=List.replicate c.toNat none := by
    rw[List.map_const',indices_natlength]
  rw[←he]
  apply List.map_congr_left
  intro j hj
  have hj':0≤j ∧ j<c := (SumLib.In_Zrange 0 c j).mpr hj
  unfold StagedConstructionCell
  rw[if_neg (by nlinarith [mul_nonneg hi (show 0≤c by omega)])]

theorem staged_zero (r c:Int) : StagedConstruction r c 0=List.replicate r.toNat (List.replicate c.toNat none) := by
  unfold StagedConstruction
  have he:(ConstructionIndices r).map (fun _=>List.replicate c.toNat (none:Option Int))=List.replicate r.toNat (List.replicate c.toNat none) := by
    rw[List.map_const',indices_natlength]
  rw[←he]
  apply List.map_congr_left
  intro i hi
  have hi':0≤i ∧ i<r := (SumLib.In_Zrange 0 r i).mpr hi
  exact staged_row_zero r c i hi'.1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P037_1266C_diverse_matrix_lib
