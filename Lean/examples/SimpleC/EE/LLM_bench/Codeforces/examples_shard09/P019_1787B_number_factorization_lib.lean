import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.Perm.Basic
import MaxMinLib.Interface
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib
open AUXLib
open scoped BigOperators
namespace Seq
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib
  (FactorProfileProduct pow_nat pow_step pow_one pow_positive prime_coprime range_snoc product_append
   rem_eq_mod quotient_eq_div extract_scale length_snoc read_last read_append_left)
end Seq
noncomputable def sum_range (lo hi:Int) (f:Int→Int):Int:=SumLib.sum (fun i=>lo≤i ∧ i<hi+1) f

def SquareFree (x:Int):Prop:=∃ps:List Int,ps≠[] ∧ ps.Nodup ∧ Forall AUXLib.Prime.prime ps ∧ x=ps.prod
def ValidFactorization (n value:Int):Prop:=∃ap:List (Int×Int),ap≠[] ∧
  Forall (fun q=>SquareFree q.1 ∧ 0<q.2) ap ∧ n=(ap.map (fun q=>Z.pow q.1 q.2)).prod ∧ value=(ap.map (fun q=>q.1*q.2)).sum
def Pre (_:Int):Prop:=True
def Spec (n out:Int):Prop:=MaxMinLib.max_value_of_subset (·≤·) (ValidFactorization n) id out
def FactorPower (ps es:List Int):Int:=Seq.FactorProfileProduct ps es
def PrimeExponentProfile (ps es:List Int):Prop:=Zlength ps=Zlength es ∧ ps.Nodup ∧ Forall AUXLib.Prime.prime ps ∧
  ∀i,0≤i ∧ i<Zlength es → 1≤Znth i es 0 ∧ Znth i es 0≤30
def FactorScan (orig rem next:Int) (ps es:List Int):Prop:=
  (2≤orig ∧ orig≤1000000000) ∧ (1≤rem ∧ rem≤orig) ∧ (2≤next ∧ next≤orig) ∧ Zlength ps≤29 ∧ PrimeExponentProfile ps es ∧
  Forall (fun p=>2≤p ∧ p<next) ps ∧ orig=rem*FactorPower ps es ∧
  ∀p,AUXLib.Prime.prime p → 2≤p ∧ p<next → ¬p∣rem
def FactorExtract (orig rem d:Int) (ps es:List Int) (e:Int):Prop:=
  (2≤orig ∧ orig≤1000000000) ∧ (1≤rem ∧ rem≤orig) ∧ (2≤d ∧ d≤orig) ∧ Zlength ps≤29 ∧ PrimeExponentProfile ps es ∧
  Forall (fun p=>2≤p ∧ p<d) ps ∧ AUXLib.Prime.prime d ∧ (0≤e ∧ e≤30) ∧ orig=rem*Z.pow d e*FactorPower ps es ∧
  (∀p,AUXLib.Prime.prime p → 2≤p ∧ p<d → ¬p∣rem) ∧ (e=0 → d∣rem)
def PrimeFactorization (orig:Int) (ps es:List Int):Prop:=
  (2≤orig ∧ orig≤1000000000) ∧ Zlength ps≤30 ∧ PrimeExponentProfile ps es ∧ orig=FactorPower ps es
def PrefixMaximum (es:List Int) (upto mx:Int):Prop:=
  (0≤upto ∧ upto≤Zlength es) ∧ (0≤mx ∧ mx≤30) ∧ (∀i,0≤i ∧ i<upto → Znth i es 0≤mx) ∧
  (upto=0 → mx=0) ∧ (0<upto → ∃i,0≤i ∧ i<upto ∧ Znth i es 0=mx)
def MaximumExponent (es:List Int) (mx:Int):Prop:=PrefixMaximum es (Zlength es) mx
def LayerPrefixValue (ps es:List Int) (k upto:Int):Int:=
  ((SumLib.Zrange 0 upto).map (fun i=>if k≤Znth i es 0 then Znth i ps 1 else 1)).prod
def LayerValue (ps es:List Int) (k:Int):Int:=LayerPrefixValue ps es k (Zlength ps)
def LayerProductPrefix (orig:Int) (ps es:List Int) (k upto prod:Int):Prop:=
  PrimeFactorization orig ps es ∧ (1≤k ∧ k≤30) ∧ (0≤upto ∧ upto≤Zlength ps) ∧ prod=LayerPrefixValue ps es k upto ∧
  (1≤prod ∧ prod≤orig) ∧ (∀i,upto≤i ∧ i<Zlength ps → k≤Znth i es 0 → prod*Znth i ps 1≤orig)
def LayerSumPrefix (orig:Int) (ps es:List Int) (mx next total:Int):Prop:=
  PrimeFactorization orig ps es ∧ MaximumExponent es mx ∧ (1≤next ∧ next≤mx+1) ∧
  total=sum_range 1 (next-1) (LayerValue ps es) ∧ (0≤total ∧ total≤orig) ∧
  (next≤mx → total+LayerValue ps es next≤orig)
def FactorizationAnswer (orig:Int) (ps es:List Int) (total:Int):Prop:=
  PrimeFactorization orig ps es ∧ ∃mx,MaximumExponent es mx ∧ total=sum_range 1 mx (LayerValue ps es) ∧ 0≤total ∧ total≤orig
def ExtractionScale (rem d e:Int):Prop:=d*d≤rem*Z.pow d e
def LayerOptimalityCertificate (orig:Int) (ps es:List Int) (mx:Int):Prop:=
  Spec orig (sum_range 1 mx (LayerValue ps es))

def rowProduct (s:Finset Int):Int:=∏p∈s,p
def rowValue (s:Finset Int):Int:=if s=∅ then 0 else rowProduct s
def rowGood (s:Finset Int):Prop:=∀p∈s,2≤p

theorem row_product_pos (s:Finset Int) (hs:rowGood s):1≤rowProduct s := by
  induction s using Finset.induction_on with
  | empty=>exact le_refl _
  | @insert p s hp ih=>
    have hv:=hs p (Finset.mem_insert_self p s)
    have ht:=ih (fun q hq=>hs q (Finset.mem_insert_of_mem hq))
    change 1≤∏q∈insert p s,q
    rw[Finset.prod_insert hp]
    change 1≤p*rowProduct s
    nlinarith

theorem row_product_nonempty (s:Finset Int) (hs:rowGood s) (hne:s.Nonempty):2≤rowProduct s := by
  obtain ⟨p,hp⟩:=hne
  have hpp:=hs p hp
  have he:rowProduct s=p*rowProduct (s.erase p):=by
    unfold rowProduct;exact (Finset.mul_prod_erase s (fun x:Int=>x) hp).symm
  have ht:=row_product_pos (s.erase p) (fun q hq=>hs q (Finset.mem_of_mem_erase hq))
  rw[he];nlinarith

theorem row_value_nonneg (s:Finset Int) (hs:rowGood s):0≤rowValue s := by
  unfold rowValue;split
  · omega
  · have hp:=row_product_pos s hs;omega

theorem row_uncross (a b:Finset Int) (ha:rowGood a) (hb:rowGood b):
    rowValue a+rowValue b≤rowValue (a∪b)+rowValue (a∩b) := by
  by_cases hea:a=∅
  · subst a;simp only[Finset.empty_union,Finset.empty_inter];change 0+rowValue b≤rowValue b+0;omega
  by_cases heb:b=∅
  · subst b;simp only[Finset.union_empty,Finset.inter_empty];exact le_refl _
  have hu:a∪b≠∅:=by intro he;have hh: a⊆(∅:Finset Int):=he ▸ Finset.subset_union_left;exact hea (Finset.subset_empty.mp hh)
  have hx:=row_product_pos (a\b) (fun p hp=>ha p (Finset.mem_sdiff.mp hp).1)
  have hy:=row_product_pos (b\a) (fun p hp=>hb p (Finset.mem_sdiff.mp hp).1)
  have hz:=row_product_pos (a∩b) (fun p hp=>ha p (Finset.mem_inter.mp hp).1)
  have hpa:rowProduct a=rowProduct (a∩b)*rowProduct (a\b):=by
    exact (Finset.prod_inter_mul_prod_diff a b (fun p:Int=>p)).symm
  have hpb:rowProduct b=rowProduct (a∩b)*rowProduct (b\a):=by
    simpa only[rowProduct,Finset.inter_comm] using (Finset.prod_inter_mul_prod_diff b a (fun p:Int=>p)).symm
  have hpu:rowProduct (a∪b)=rowProduct a*rowProduct (b\a):=by
    unfold rowProduct
    rw[←Finset.union_sdiff_self_eq_union,Finset.prod_union Finset.disjoint_sdiff]
  simp only[rowValue,if_neg hea,if_neg heb,if_neg hu]
  by_cases he:a∩b=∅
  · rw[if_pos he]
    have hz0:rowProduct (a∩b)=1:=by rw[he];rfl
    have hane:(a\b).Nonempty:=by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hh;have hx0:rowProduct (a\b)=1:=by rw[hh];rfl
      have hp:=row_product_nonempty a ha (Finset.nonempty_iff_ne_empty.mpr hea)
      rw[hpa,hz0,hx0] at hp;omega
    have hbne:(b\a).Nonempty:=by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hh;have hy0:rowProduct (b\a)=1:=by rw[hh];rfl
      have hp:=row_product_nonempty b hb (Finset.nonempty_iff_ne_empty.mpr heb)
      rw[hpb,hz0,hy0] at hp;omega
    have hx2:=row_product_nonempty (a\b) (fun p hp=>ha p (Finset.mem_sdiff.mp hp).1) hane
    have hy2:=row_product_nonempty (b\a) (fun p hp=>hb p (Finset.mem_sdiff.mp hp).1) hbne
    rw[hpu,hpa,hpb,hz0];nlinarith
  · rw[if_neg he,hpu,hpa,hpb]
    have hm:0≤(rowProduct (a\b)-1)*(rowProduct (b\a)-1):=mul_nonneg (by omega) (by omega)
    have hh:=mul_nonneg (show 0≤rowProduct (a∩b) by omega) hm
    nlinarith

def unionRows : List (Finset Int) → Finset Int
  | []=>∅
  | r::rs=>r∪unionRows rs
def residualRows : List (Finset Int) → List (Finset Int)
  | []=>[]
  | r::rs=>(r∩unionRows rs)::residualRows rs
def rowsValue (rs:List (Finset Int)):Int:=(rs.map rowValue).sum
def rowsCount (p:Int):List (Finset Int)→Int
  | []=>0
  | r::rs=>(if p∈r then 1 else 0)+rowsCount p rs
def rowsGood (rs:List (Finset Int)):Prop:=∀r∈rs,rowGood r
def rowsNested : List (Finset Int)→Prop
  | []=>True
  | r::rs=>(∀s∈rs,s⊆r) ∧ rowsNested rs

theorem union_mem (p:Int) (rs:List (Finset Int)):p∈unionRows rs ↔ ∃r∈rs,p∈r := by
  induction rs with
  | nil=>simp only[unionRows,Finset.not_mem_empty,List.not_mem_nil,false_and,exists_false]
  | cons r rs ih=>
    simp only[unionRows,Finset.mem_union,ih,List.mem_cons]
    constructor
    · rintro (hp|⟨s,hs,hp⟩)
      · exact ⟨r,Or.inl rfl,hp⟩
      · exact ⟨s,Or.inr hs,hp⟩
    · rintro ⟨s,(rfl|hs),hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨s,hs,hp⟩

theorem union_good (rs:List (Finset Int)) (h:rowsGood rs):rowGood (unionRows rs) := by
  intro p hp;obtain ⟨r,hr,hp⟩:=(union_mem p rs).mp hp;exact h r hr p hp

theorem residual_good (rs:List (Finset Int)) (h:rowsGood rs):rowsGood (residualRows rs) := by
  induction rs with
  | nil=>intro r hr;cases hr
  | cons r rs ih=>
    intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · intro p hp;exact h r List.mem_cons_self p (Finset.mem_inter.mp hp).1
    · exact ih (fun t ht=>h t (List.mem_cons_of_mem r ht)) s hs

theorem rows_value_merge (rs:List (Finset Int)) (h:rowsGood rs):
    rowsValue rs≤rowValue (unionRows rs)+rowsValue (residualRows rs) := by
  induction rs with
  | nil=>change (0:Int)≤0+0;omega
  | cons r rs ih=>
    have ht:rowsGood rs:=fun s hs=>h s (List.mem_cons_of_mem r hs)
    have hh:=ih ht
    have hc:=row_uncross r (unionRows rs) (h r List.mem_cons_self) (union_good rs ht)
    change rowValue r+rowsValue rs≤rowValue (r∪unionRows rs)+(rowValue (r∩unionRows rs)+rowsValue (residualRows rs))
    omega

theorem rows_count_nonneg (p:Int) (rs:List (Finset Int)):0≤rowsCount p rs := by
  induction rs with
  | nil=>exact le_refl _
  | cons r rs ih=>unfold rowsCount;split <;> omega

theorem rows_count_zero (p:Int) (rs:List (Finset Int)):rowsCount p rs=0 ↔ p∉unionRows rs := by
  induction rs with
  | nil=>exact ⟨fun _=>Finset.notMem_empty p,fun _=>rfl⟩
  | cons r rs ih=>
    have hn:=rows_count_nonneg p rs
    by_cases hp:p∈r
    · simp only[rowsCount,unionRows,Finset.mem_union,hp,if_true,true_or,not_true_eq_false,iff_false];omega
    · simp only[rowsCount,unionRows,Finset.mem_union,hp,if_false,zero_add,false_or,ih]

theorem residual_count (p:Int) (rs:List (Finset Int)):
    rowsCount p rs=(if p∈unionRows rs then 1 else 0)+rowsCount p (residualRows rs) := by
  induction rs with
  | nil=>simp only[rowsCount,unionRows,residualRows,Finset.not_mem_empty,if_false,add_zero]
  | cons r rs ih=>
    simp only[rowsCount,unionRows,residualRows,Finset.mem_union,Finset.mem_inter]
    by_cases hp:p∈r <;> by_cases ht:p∈unionRows rs <;> simp only[hp,ht,if_true,if_false,true_or,false_or,true_and,false_and,or_true,or_false] at ih ⊢ <;> omega

theorem rows_zero_value (rs:List (Finset Int)) (hz:∀p,rowsCount p rs=0):rowsValue rs=0 := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    have hr:r=∅:=by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro p hp
      have hh:=(rows_count_zero p (r::rs)).mp (hz p)
      exact hh (Finset.mem_union_left _ hp)
    have ht:∀p,rowsCount p rs=0:=by intro p;simpa only[rowsCount,hr,Finset.not_mem_empty,if_false,zero_add] using hz p
    change rowValue r+rowsValue rs=0
    rw[hr,ih ht];rfl

theorem nested_optimal (canonical other:List (Finset Int))
    (hc:rowsGood canonical) (ho:rowsGood other) (hn:rowsNested canonical)
    (hcounts:∀p,rowsCount p canonical=rowsCount p other):rowsValue other≤rowsValue canonical := by
  induction canonical generalizing other with
  | nil=>
    have he:=rows_zero_value other (fun p=>(hcounts p).symm)
    rw[he];exact le_refl _
  | cons r rs ih=>
    have hu:unionRows other=r:=by
      apply Finset.ext;intro p
      have he: p∈unionRows (r::rs) ↔ p∈r:=by
        constructor
        · intro hp
          rcases Finset.mem_union.mp hp with hp|hp
          · exact hp
          · obtain ⟨s,hs,hp⟩:=(union_mem p rs).mp hp;exact hn.1 s hs hp
        · intro hp;exact Finset.mem_union_left _ hp
      by_cases hp:p∈r
      · have hp':p∈unionRows other:=by
          by_contra hnot
          have hz:=(rows_count_zero p other).mpr hnot
          have hh:=hcounts p;rw[rowsCount,if_pos hp,hz] at hh
          have hnn:=rows_count_nonneg p rs;omega
        exact iff_of_true hp' hp
      · have hz:rowsCount p (r::rs)=0:=(rows_count_zero p _).mpr (fun hh=>hp (he.mp hh))
        have hp':p∉unionRows other:=(rows_count_zero p _).mp (by rw[←hcounts p];exact hz)
        exact iff_of_false hp' hp
    have ht:∀p,rowsCount p rs=rowsCount p (residualRows other):=by
      intro p
      have hh:=hcounts p
      rw[rowsCount,residual_count p other,hu] at hh
      omega
    have hb:=ih (residualRows other) (fun s hs=>hc s (List.mem_cons_of_mem r hs)) (residual_good other ho) hn.2 ht
    have hm:=rows_value_merge other ho
    rw[hu] at hm
    change rowsValue other≤rowValue r+rowsValue rs
    omega

theorem prime_product_member (p:Int) (xs:List Int) (hp:AUXLib.Prime.prime p)
    (hx:Forall AUXLib.Prime.prime xs) (hd:p∣xs.prod):p∈xs := by
  induction xs with
  | nil=>
    have hpp:=AUXLib.Prime.prime_ge_2 p hp
    have hh:=Int.le_of_dvd (by omega:(0:Int)<1) hd
    omega
  | cons q qs ih=>
    have hqp:=hx.mem List.mem_cons_self
    have hqt:Forall AUXLib.Prime.prime qs:=Forall.iff_forall_mem.mpr (fun r hr=>hx.mem (List.mem_cons_of_mem q hr))
    have hh:=AUXLib.Prime.prime_mult p hp q qs.prod ((Z.divide_iff_dvd _ _).mpr hd)
    rcases hh with hh|hh
    · have he:=AUXLib.Prime.prime_divisors q hqp p hh
      have hp2:=AUXLib.Prime.prime_ge_2 p hp;have hq2:=AUXLib.Prime.prime_ge_2 q hqp
      have hpq:p=q:=by omega
      exact List.mem_cons.mpr (Or.inl hpq)
    · exact List.mem_cons_of_mem q (ih hqt ((Z.divide_iff_dvd _ _).mp hh))

theorem prime_products_perm (xs ys:List Int) (hx:Forall AUXLib.Prime.prime xs)
    (hy:Forall AUXLib.Prime.prime ys) (he:xs.prod=ys.prod):xs.Perm ys := by
  induction xs generalizing ys with
  | nil=>
    cases ys with
    | nil=>exact List.Perm.refl _
    | cons p ps=>
      have hp:=AUXLib.Prime.prime_ge_2 p (hy.mem List.mem_cons_self)
      have hd:p∣(p::ps).prod:=⟨ps.prod,rfl⟩
      rw[←he] at hd
      have hh:=Int.le_of_dvd (by omega:(0:Int)<1) hd
      omega
  | cons p ps ih=>
    have hp:=hx.mem List.mem_cons_self
    have hd:p∣ys.prod:=by rw[←he];exact ⟨ps.prod,rfl⟩
    have hm:=prime_product_member p ys hp hy hd
    have hpt:Forall AUXLib.Prime.prime ps:=Forall.iff_forall_mem.mpr (fun q hq=>hx.mem (List.mem_cons_of_mem p hq))
    have hyt:Forall AUXLib.Prime.prime (ys.erase p):=Forall.iff_forall_mem.mpr (fun q hq=>hy.mem (List.mem_of_mem_erase hq))
    have hprod:ps.prod=(ys.erase p).prod:=by
      have he':p*ps.prod=p*(ys.erase p).prod:=he.trans (List.prod_erase hm).symm
      exact mul_left_cancel₀ (by have hh:=AUXLib.Prime.prime_ge_2 p hp;omega) he'
    exact (List.Perm.cons p (ih _ hpt hyt hprod)).trans (List.perm_cons_erase hm).symm

noncomputable def rowsFlat (rs:List (Finset Int)):List Int:=(rs.map Finset.toList).flatten
def rowsProduct (rs:List (Finset Int)):Int:=(rs.map rowProduct).prod

theorem rows_flat_prod (rs:List (Finset Int)):(rowsFlat rs).prod=rowsProduct rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    change (r.toList++rowsFlat rs).prod=rowProduct r*rowsProduct rs
    rw[List.prod_append,Finset.prod_toList,ih];rfl

theorem rows_flat_prime (rs:List (Finset Int)) (h:∀r∈rs,∀p∈r,AUXLib.Prime.prime p):
    Forall AUXLib.Prime.prime (rowsFlat rs) := by
  apply Forall.iff_forall_mem.mpr
  intro p hp
  obtain ⟨xs,hxs,hp⟩:=List.mem_flatten.mp hp
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hxs
  exact h r hr p (Finset.mem_toList.mp hp)

theorem rows_flat_count (p:Int) (rs:List (Finset Int)):
    ((rowsFlat rs).count p:Int)=rowsCount p rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    change ((List.count p (r.toList++rowsFlat rs):Nat):Int)=(if p∈r then 1 else 0)+rowsCount p rs
    rw[List.count_append,Nat.cast_add,ih]
    by_cases hp:p∈r
    · rw[if_pos hp,List.count_eq_one_of_mem r.nodup_toList (Finset.mem_toList.mpr hp)]
      rfl
    · rw[if_neg hp,List.count_eq_zero.mpr (fun hh=>hp (Finset.mem_toList.mp hh))]
      rfl

theorem rows_product_counts (rs ts:List (Finset Int))
    (hr:∀r∈rs,∀p∈r,AUXLib.Prime.prime p) (ht:∀r∈ts,∀p∈r,AUXLib.Prime.prime p)
    (he:rowsProduct rs=rowsProduct ts):∀p,rowsCount p rs=rowsCount p ts := by
  have hperm:=prime_products_perm (rowsFlat rs) (rowsFlat ts) (rows_flat_prime rs hr) (rows_flat_prime ts ht)
    (by rw[rows_flat_prod,rows_flat_prod,he])
  intro p
  rw[←rows_flat_count,←rows_flat_count,hperm.count_eq p]

theorem rows_product_append (rs ts:List (Finset Int)):rowsProduct (rs++ts)=rowsProduct rs*rowsProduct ts := by
  simp only[rowsProduct,List.map_append,List.prod_append]
theorem rows_value_append (rs ts:List (Finset Int)):rowsValue (rs++ts)=rowsValue rs+rowsValue ts := by
  simp only[rowsValue,List.map_append,List.sum_append]
theorem rows_replicate_product (r:Finset Int) (k:Nat):rowsProduct (List.replicate k r)=(rowProduct r)^k := by
  simp only[rowsProduct,List.map_replicate,List.prod_replicate]
theorem rows_replicate_value (r:Finset Int) (k:Nat):rowsValue (List.replicate k r)=(k:Int)*rowValue r := by
  simp only[rowsValue,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
theorem identity_map (xs:List Int):xs.map (fun p:Int=>p)=xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rw[List.map_cons,ih]

theorem squarefree_row (x:Int) (h:SquareFree x):
    ∃r:Finset Int,r.Nonempty ∧ (∀p∈r,AUXLib.Prime.prime p) ∧ rowProduct r=x ∧ rowValue r=x := by
  obtain ⟨ps,hne,hnd,hpr,hx⟩:=h
  have hp:rowProduct ps.toFinset=x:=by
    rw[hx];simpa only[rowProduct,identity_map] using List.prod_toFinset (fun p:Int=>p) hnd
  have hn:ps.toFinset.Nonempty:=by
    cases ps with
    | nil=>exact False.elim (hne rfl)
    | cons p ps=>exact ⟨p,List.mem_toFinset.mpr List.mem_cons_self⟩
  exact ⟨ps.toFinset,hn,(fun p hp=>hpr.mem (List.mem_toFinset.mp hp)),hp,by rw[rowValue,if_neg (Finset.nonempty_iff_ne_empty.mp hn),hp]⟩

theorem expand_factors (ap:List (Int×Int)) (h:Forall (fun q=>SquareFree q.1 ∧ 0<q.2) ap):
    ∃rs:List (Finset Int),(∀r∈rs,r.Nonempty ∧ ∀p∈r,AUXLib.Prime.prime p) ∧
      rowsProduct rs=(ap.map (fun q=>Z.pow q.1 q.2)).prod ∧ rowsValue rs=(ap.map (fun q=>q.1*q.2)).sum := by
  induction ap with
  | nil=>exact ⟨[],(by intro r hr;cases hr),rfl,rfl⟩
  | cons q qs ih=>
    have hq:=h.mem List.mem_cons_self
    have ht:Forall (fun q=>SquareFree q.1 ∧ 0<q.2) qs:=Forall.iff_forall_mem.mpr (fun r hr=>h.mem (List.mem_cons_of_mem q hr))
    obtain ⟨r,hr,hpr,hprod,hval⟩:=squarefree_row q.1 hq.1
    obtain ⟨rs,hrs,hps,hvs⟩:=ih ht
    refine ⟨List.replicate q.2.toNat r++rs,?_,?_,?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs|hs
      · have he:=List.eq_of_mem_replicate hs;subst s;exact ⟨hr,hpr⟩
      · exact hrs s hs
    · rw[rows_product_append,rows_replicate_product,hprod,hps]
      change q.1^q.2.toNat*(qs.map (fun q=>Z.pow q.1 q.2)).prod=Z.pow q.1 q.2*(qs.map (fun q=>Z.pow q.1 q.2)).prod
      rw[Seq.pow_nat q.1 q.2 (by omega)]
    · rw[rows_value_append,rows_replicate_value,hval,hvs]
      have hcast:(q.2.toNat:Int)=q.2:=by omega
      rw[hcast,List.map_cons,List.sum_cons,mul_comm q.2 q.1]

theorem valid_to_rows (n value:Int) (h:ValidFactorization n value):
    ∃rs:List (Finset Int),(∀r∈rs,r.Nonempty ∧ ∀p∈r,AUXLib.Prime.prime p) ∧ rowsProduct rs=n ∧ rowsValue rs=value := by
  obtain ⟨ap,_,hap,hn,hv⟩:=h
  obtain ⟨rs,hr,hp,hs⟩:=expand_factors ap hap
  exact ⟨rs,hr,hp.trans hn.symm,hs.trans hv.symm⟩

theorem rows_valid (rs:List (Finset Int)) (hne:rs≠[])
    (h:∀r∈rs,r.Nonempty ∧ ∀p∈r,AUXLib.Prime.prime p):ValidFactorization (rowsProduct rs) (rowsValue rs) := by
  refine ⟨rs.map (fun r=>(rowProduct r,(1:Int))),?_,?_,?_,?_⟩
  · intro he;cases rs with
    | nil=>exact hne rfl
    | cons r rs=>cases he
  · apply Forall.iff_forall_mem.mpr
    intro q hq;obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hq
    refine ⟨⟨r.toList,?_,r.nodup_toList,Forall.iff_forall_mem.mpr (fun p hp=>(h r hr).2 p (Finset.mem_toList.mp hp)),(Finset.prod_toList r).symm⟩,by omega⟩
    intro he
    obtain ⟨p,hp⟩:=(h r hr).1
    have hh:=Finset.mem_toList.mpr hp;rw[he] at hh;cases hh
  · simp only[List.map_map]
    change (rs.map rowProduct).prod=(rs.map (fun r=>Z.pow (rowProduct r) 1)).prod
    congr 1;apply List.map_congr_left;intro r hr;exact (Seq.pow_one _).symm
  · simp only[List.map_map]
    change (rs.map rowValue).sum=(rs.map (fun r=>rowProduct r*1)).sum
    congr 1;apply List.map_congr_left;intro r hr
    rw[rowValue,if_neg (Finset.nonempty_iff_ne_empty.mp (h r hr).1),mul_one]

theorem canonical_maximal (canonical:List (Finset Int)) (hn:rowsNested canonical)
    (hc:∀r∈canonical,∀p∈r,AUXLib.Prime.prime p) (n value:Int)
    (hprod:rowsProduct canonical=n) (hv:ValidFactorization n value):value≤rowsValue canonical := by
  obtain ⟨other,ho,hp,hvalue⟩:=valid_to_rows n value hv
  have hcounts:=rows_product_counts canonical other hc (fun r hr=>(ho r hr).2) (hprod.trans hp.symm)
  have hb:=nested_optimal canonical other
    (fun r hr p hp=>AUXLib.Prime.prime_ge_2 p (hc r hr p hp))
    (fun r hr p hp=>AUXLib.Prime.prime_ge_2 p ((ho r hr).2 p hp)) hn hcounts
  rw[hvalue] at hb;exact hb

theorem range_length (low:Int) (n:Nat):Zlength (SumLib.Zrange_aux low n)=n := by
  induction n generalizing low with
  | zero=>rfl
  | succ n ih=>simp only[SumLib.Zrange_aux,Zlength_cons,ih,Int.natCast_add,Int.natCast_one]
theorem range_nth (n:Nat) (low i:Int) (hi:0≤i ∧ i<n):Znth i (SumLib.Zrange_aux low n) 0=low+i := by
  induction n generalizing low i with
  | zero=>omega
  | succ n ih=>
    rw[SumLib.Zrange_aux]
    by_cases hz:i=0
    · subst i;rw[Znth0_cons,Int.add_zero]
    · rw[Znth_cons 0 i low (SumLib.Zrange_aux (low+1) n) (by omega),ih (low+1) (i-1) (by omega)];omega
theorem range_len (lo hi:Int) (h:lo≤hi):Zlength (SumLib.Zrange lo hi)=hi-lo := by
  unfold SumLib.Zrange;rw[range_length];omega
theorem range_snoc (lo hi:Int) (h:lo≤hi):SumLib.Zrange lo (hi+1)=SumLib.Zrange lo hi++[hi] := by
  unfold SumLib.Zrange
  rw[show (hi+1-lo).toNat=(hi-lo).toNat+1 by omega,SumLib.Zrange_aux_app]
  have he:lo+Int.ofNat (hi-lo).toNat=hi:=by change lo+((hi-lo).toNat:Int)=hi;omega
  rw[he];rfl

theorem indices_map (xs:List Int):((SumLib.Zrange 0 (Zlength xs)).map (fun i=>Znth i xs 1))=xs := by
  apply (ListLib.list_eq_ext _ _ 1).mpr
  refine ⟨?_,?_⟩
  · rw[ListLib.Zlength_map]
    change Zlength (SumLib.Zrange 0 (Zlength xs))=Zlength xs
    rw[range_len _ _ (Zlength_nonneg xs),Int.sub_zero]
  · intro i hi
    have hr:0≤i ∧ i<Zlength (SumLib.Zrange 0 (Zlength xs)):=by
      change 0≤i ∧ i<Zlength ((SumLib.Zrange 0 (Zlength xs)).map (fun i=>Znth i xs 1)) at hi
      have hm:Zlength ((SumLib.Zrange 0 (Zlength xs)).map (fun i=>Znth i xs 1))=Zlength (SumLib.Zrange 0 (Zlength xs)):=ListLib.Zlength_map _ _
      rw[hm] at hi
      exact hi
    rw[ListLib.Znth_map _ _ i 0 1 hr]
    have hib:0≤i ∧ i<Zlength xs:=by rw[range_len _ _ (Zlength_nonneg xs),Int.sub_zero] at hr;exact hr
    have he:Znth i (SumLib.Zrange 0 (Zlength xs)) 0=i:=by
      unfold SumLib.Zrange;rw[range_nth _ 0 i (by omega),Int.zero_add]
    change Znth (Znth i (SumLib.Zrange 0 (Zlength xs)) 0) xs 1=Znth i xs 1
    rw[he]

def layerList (ps es:List Int) (k:Int):List Int:=
  (((SumLib.Zrange 0 (Zlength ps)).filter (fun i=>decide (k≤Znth i es 0))).map (fun i=>Znth i ps 1))
def layerSet (ps es:List Int) (k:Int):Finset Int:=(layerList ps es k).toFinset
def layerRows (ps es:List Int) (mx:Int):List (Finset Int):=(SumLib.Zrange 1 (mx+1)).map (layerSet ps es)

theorem layer_sublist (ps es:List Int) (k:Int):(layerList ps es k).Sublist ps := by
  have hh: (layerList ps es k).Sublist ((SumLib.Zrange 0 (Zlength ps)).map (fun i=>Znth i ps 1)):=
    List.Sublist.map _ List.filter_sublist
  rw[indices_map] at hh;exact hh

theorem layer_prime (ps es:List Int) (k:Int) (hp:Forall AUXLib.Prime.prime ps):
    ∀p∈layerSet ps es k,AUXLib.Prime.prime p := by
  intro p hm
  exact hp.mem ((layer_sublist ps es k).subset (List.mem_toFinset.mp hm))

theorem layer_mem (ps es:List Int) (k p:Int):p∈layerSet ps es k ↔
    ∃i,0≤i ∧ i<Zlength ps ∧ k≤Znth i es 0 ∧ Znth i ps 1=p := by
  constructor
  · intro hp
    obtain ⟨i,hi,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨hr,hk⟩:=List.mem_filter.mp hi
    have hb:=(SumLib.In_Zrange 0 (Zlength ps) i).mpr hr
    exact ⟨i,hb.1,hb.2,of_decide_eq_true hk,he⟩
  · rintro ⟨i,hi,hi',hk,he⟩
    apply List.mem_toFinset.mpr;apply List.mem_map.mpr
    exact ⟨i,List.mem_filter.mpr ⟨(SumLib.In_Zrange _ _ _).mp ⟨hi,hi'⟩,decide_eq_true hk⟩,he⟩

theorem layer_subset (ps es:List Int) (k l:Int) (h:k≤l):layerSet ps es l⊆layerSet ps es k := by
  intro p hp
  obtain ⟨i,hi,hi',hk,he⟩:=(layer_mem ps es l p).mp hp
  exact (layer_mem ps es k p).mpr ⟨i,hi,hi',by omega,he⟩

theorem layer_nonempty (ps es:List Int) (mx k:Int) (hl:Zlength ps=Zlength es)
    (hm:MaximumExponent es mx) (hk:1≤k ∧ k≤mx): (layerSet ps es k).Nonempty := by
  have hn:0<Zlength es:=by
    have hh:=Zlength_nonneg es
    by_contra hbad;have he:Zlength es=0:=by omega
    have hz:=hm.2.2.2.1 he;omega
  obtain ⟨i,hi,hi',he⟩:=hm.2.2.2.2 hn
  exact ⟨Znth i ps 1,(layer_mem ps es k _).mpr ⟨i,hi,by omega,by omega,rfl⟩⟩

theorem layer_product (ps es:List Int) (k:Int) (hnd:ps.Nodup):rowProduct (layerSet ps es k)=LayerValue ps es k := by
  change (∏p∈(layerList ps es k).toFinset,p)=LayerValue ps es k
  rw[List.prod_toFinset (fun p:Int=>p) (hnd.sublist (layer_sublist ps es k))]
  rw[identity_map]
  change (layerList ps es k).prod=LayerValue ps es k
  unfold LayerValue LayerPrefixValue
  rw[List.prod_map_ite]
  simp only[List.map_const',List.prod_replicate,one_pow,mul_one]
  rfl

theorem layer_rows_nested (ps es:List Int) (mx:Int):rowsNested (layerRows ps es mx) := by
  have aux:∀n lo,rowsNested ((SumLib.Zrange_aux lo n).map (layerSet ps es)):=by
    intro n;induction n with
    | zero=>intro lo;trivial
    | succ n ih=>
      intro lo;refine ⟨?_,ih (lo+1)⟩
      intro s hs
      obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hs
      have hb:lo+1≤k:=by
        have he:SumLib.Zrange_aux (lo+1) n=SumLib.Zrange (lo+1) (lo+1+n):=by
          unfold SumLib.Zrange;congr 1;omega
        rw[he] at hk;exact ((SumLib.In_Zrange _ _ _).mpr hk).1
      exact layer_subset ps es lo k (by omega)
  exact aux _ _

theorem prod_matrix (xs ys:List Int) (f:Int→Int→Int):
    (xs.map (fun x=>(ys.map (f x)).prod)).prod=(ys.map (fun y=>(xs.map (fun x=>f x y)).prod)).prod := by
  induction xs with
  | nil=>simp only[List.map_nil,List.prod_nil,List.map_const',List.prod_replicate,one_pow]
  | cons x xs ih=>
    simp only[List.map_cons,List.prod_cons]
    rw[List.prod_map_mul,ih]

theorem threshold_product (p mx e:Int) (hm:0≤mx) (he:0≤e ∧ e≤mx):
    ((SumLib.Zrange 1 (mx+1)).map (fun k=>if k≤e then p else 1)).prod=Z.pow p e := by
  have aux:∀m:Nat,∀e:Int,0≤e ∧ e≤m →
      ((SumLib.Zrange 1 ((m:Int)+1)).map (fun k=>if k≤e then p else 1)).prod=Z.pow p e:=by
    intro m;induction m with
    | zero=>
      intro e he
      have he0:e=0:=by omega
      subst e;rfl
    | succ m ih=>
      intro e he
      have hmcast:((m+1:Nat):Int)=(m:Int)+1:=by omega
      rw[hmcast,range_snoc 1 ((m:Int)+1) (by omega),List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
      by_cases hle:e≤(m:Int)
      · rw[if_neg (by omega),mul_one,ih e ⟨he.1,hle⟩]
      · have heq:e=(m:Int)+1:=by omega
        subst e
        have hemap:(SumLib.Zrange 1 ((m:Int)+1)).map (fun k=>if k≤(m:Int)+1 then p else 1)=
            (SumLib.Zrange 1 ((m:Int)+1)).map (fun k=>if k≤(m:Int) then p else 1):=by
          apply List.map_congr_left;intro k hk
          have hb:=(SumLib.In_Zrange _ _ _).mpr hk
          rw[if_pos (by omega),if_pos (by omega)]
        rw[hemap,if_pos (le_refl _),ih m (by omega),Seq.pow_step p m (by omega)]
  have hc:(mx.toNat:Int)=mx:=by omega
  simpa only[hc] using aux mx.toNat e (by omega)

theorem layer_rows_product (ps es:List Int) (mx:Int) (hp:PrimeExponentProfile ps es)
    (hm:MaximumExponent es mx):rowsProduct (layerRows ps es mx)=FactorPower ps es := by
  unfold rowsProduct layerRows
  rw[List.map_map]
  change ((SumLib.Zrange 1 (mx+1)).map (fun k=>rowProduct (layerSet ps es k))).prod=FactorPower ps es
  have he:(SumLib.Zrange 1 (mx+1)).map (fun k=>rowProduct (layerSet ps es k))=
      (SumLib.Zrange 1 (mx+1)).map (fun k=>LayerValue ps es k):=by
    apply List.map_congr_left;intro k hk;exact layer_product ps es k hp.2.1
  rw[he]
  unfold LayerValue LayerPrefixValue
  rw[prod_matrix]
  change ((SumLib.Zrange 0 (Zlength ps)).map _).prod=((SumLib.Zrange 0 (Zlength ps)).map _).prod
  congr 1;apply List.map_congr_left;intro i hi
  have hb:=(SumLib.In_Zrange _ _ _).mpr hi
  have hbi:0≤i ∧ i<Zlength es:=by rw[←hp.1];exact hb
  have he:=hp.2.2.2 i hbi
  exact threshold_product _ mx _ hm.2.1.1 ⟨by omega,hm.2.2.1 i hbi⟩

theorem factorization_nonempty (orig:Int) (ps es:List Int) (hf:PrimeFactorization orig ps es):ps≠[] := by
  intro he;subst ps
  have hn:=hf.2.2.2
  change orig=1 at hn
  have hb:=hf.1;omega

theorem maximum_positive (orig:Int) (ps es:List Int) (mx:Int)
    (hf:PrimeFactorization orig ps es) (hm:MaximumExponent es mx):1≤mx ∧ mx≤30 := by
  have hp:0<Zlength ps:=by cases ps with
    | nil=>exact False.elim (factorization_nonempty orig [] es hf rfl)
    | cons p ps=>rw[Zlength_cons];have hh:=Zlength_nonneg ps;omega
  have hlen:=hf.2.2.1.1
  have he:=hf.2.2.1.2.2.2 0 (by omega)
  have hmx:=hm.2.2.1 0 (by omega)
  have hb:=hm.2.1
  omega

theorem layer_rows_good (orig:Int) (ps es:List Int) (mx:Int)
    (hf:PrimeFactorization orig ps es) (hm:MaximumExponent es mx):
    ∀r∈layerRows ps es mx,r.Nonempty ∧ ∀p∈r,AUXLib.Prime.prime p := by
  intro r hr
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hr
  have hb:=(SumLib.In_Zrange _ _ _).mpr hk
  exact ⟨layer_nonempty ps es mx k hf.2.2.1.1 hm (by omega),layer_prime ps es k hf.2.2.1.2.2.1⟩

theorem layer_rows_nonempty (orig:Int) (ps es:List Int) (mx:Int)
    (hf:PrimeFactorization orig ps es) (hm:MaximumExponent es mx):layerRows ps es mx≠[] := by
  have hb:=maximum_positive orig ps es mx hf hm
  have hmemb:layerSet ps es 1∈layerRows ps es mx:=List.mem_map.mpr ⟨1,(SumLib.In_Zrange _ _ _).mp (by omega),rfl⟩
  intro he;rw[he] at hmemb;cases hmemb

theorem map_sum_fold (xs:List Int) (f:Int→Int):(xs.map f).sum=xs.foldr (fun i acc=>f i+acc) 0 := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rw[List.map_cons,List.sum_cons,List.foldr_cons,ih]

theorem layer_rows_value (orig:Int) (ps es:List Int) (mx:Int)
    (hf:PrimeFactorization orig ps es) (hm:MaximumExponent es mx):
    rowsValue (layerRows ps es mx)=sum_range 1 mx (LayerValue ps es) := by
  unfold rowsValue layerRows
  rw[List.map_map]
  change ((SumLib.Zrange 1 (mx+1)).map (fun k=>rowValue (layerSet ps es k))).sum=sum_range 1 mx (LayerValue ps es)
  have hm':(SumLib.Zrange 1 (mx+1)).map (fun k=>rowValue (layerSet ps es k))=
      (SumLib.Zrange 1 (mx+1)).map (LayerValue ps es):=by
    apply List.map_congr_left;intro k hk
    have hb:=(SumLib.In_Zrange _ _ _).mpr hk
    have hn:=layer_nonempty ps es mx k hf.2.2.1.1 hm (by omega)
    rw[rowValue,if_neg (Finset.nonempty_iff_ne_empty.mp hn),layer_product ps es k hf.2.2.1.2.1]
  rw[hm',map_sum_fold]
  rfl

theorem layer_certificate (orig:Int) (ps es:List Int) (mx:Int)
    (hf:PrimeFactorization orig ps es) (hm:MaximumExponent es mx):LayerOptimalityCertificate orig ps es mx := by
  have hgood:=layer_rows_good orig ps es mx hf hm
  have hprod:rowsProduct (layerRows ps es mx)=orig:=(layer_rows_product ps es mx hf.2.2.1 hm).trans hf.2.2.2.symm
  have hval:=layer_rows_value orig ps es mx hf hm
  refine ⟨sum_range 1 mx (LayerValue ps es),⟨?_,?_⟩,rfl⟩
  · have hh:=rows_valid (layerRows ps es mx) (layer_rows_nonempty orig ps es mx hf hm) hgood
    rw[hprod,hval] at hh;exact hh
  · intro other hv
    have hh:=canonical_maximal (layerRows ps es mx) (layer_rows_nested ps es mx)
      (fun r hr=>(hgood r hr).2) orig other hprod hv
    rw[hval] at hh;exact hh

theorem rows_product_positive (rs:List (Finset Int)) (hg:rowsGood rs):1≤rowsProduct rs := by
  induction rs with
  | nil=>exact le_refl _
  | cons r rs ih=>
    have hr:=row_product_pos r (hg r List.mem_cons_self)
    have ht:=ih (fun s hs=>hg s (List.mem_cons_of_mem r hs))
    change 1≤rowProduct r*rowsProduct rs
    nlinarith

theorem rows_product_nonempty (rs:List (Finset Int)) (hne:rs≠[]) (hg:rowsGood rs)
    (hr:∀r∈rs,r.Nonempty):2≤rowsProduct rs := by
  cases rs with
  | nil=>exact False.elim (hne rfl)
  | cons r rs=>
    have hp:=row_product_nonempty r (hg r List.mem_cons_self) (hr r List.mem_cons_self)
    have ht:=rows_product_positive rs (fun s hs=>hg s (List.mem_cons_of_mem r hs))
    change 2≤rowProduct r*rowsProduct rs;nlinarith

theorem rows_value_bound (rs:List (Finset Int)) (hg:rowsGood rs) (hr:∀r∈rs,r.Nonempty):
    0≤rowsValue rs ∧ rowsValue rs≤rowsProduct rs := by
  induction rs with
  | nil=>change (0:Int)≤0 ∧ (0:Int)≤1;omega
  | cons r rs ih=>
    have hgt:rowsGood rs:=fun s hs=>hg s (List.mem_cons_of_mem r hs)
    have hrt:∀s∈rs,s.Nonempty:=fun s hs=>hr s (List.mem_cons_of_mem r hs)
    have hp:=row_product_nonempty r (hg r List.mem_cons_self) (hr r List.mem_cons_self)
    have hv:rowValue r=rowProduct r:=by rw[rowValue,if_neg (Finset.nonempty_iff_ne_empty.mp (hr r List.mem_cons_self))]
    have ht:=ih hgt hrt
    change 0≤rowValue r+rowsValue rs ∧ rowValue r+rowsValue rs≤rowProduct r*rowsProduct rs
    rw[hv]
    by_cases he:rs=[]
    · subst rs;change 0≤rowProduct r+0 ∧ rowProduct r+0≤rowProduct r*1;omega
    · have hp2:=rows_product_nonempty rs he hgt hrt
      constructor
      · omega
      · nlinarith

theorem layer_total_bound (orig:Int) (ps es:List Int) (mx:Int)
    (hf:PrimeFactorization orig ps es) (hm:MaximumExponent es mx):
    0≤sum_range 1 mx (LayerValue ps es) ∧ sum_range 1 mx (LayerValue ps es)≤orig := by
  have hg:=layer_rows_good orig ps es mx hf hm
  have hb:=rows_value_bound (layerRows ps es mx)
    (fun r hr p hp=>AUXLib.Prime.prime_ge_2 p ((hg r hr).2 p hp)) (fun r hr=>(hg r hr).1)
  rw[layer_rows_value orig ps es mx hf hm,layer_rows_product ps es mx hf.2.2.1 hm,←hf.2.2.2] at hb
  exact hb

theorem prime_factor (n:Int) (hn:1<n):∃p,AUXLib.Prime.prime p ∧ p∣n := by
  classical
  by_cases hp:AUXLib.Prime.prime n
  · exact ⟨n,hp,dvd_refl _⟩
  · obtain ⟨a,ha,hd⟩:=AUXLib.Prime.not_prime_divide n hn hp
    obtain ⟨p,hp,hpa⟩:=prime_factor a ha.1
    exact ⟨p,hp,dvd_trans hpa ((Z.divide_iff_dvd _ _).mp hd)⟩
termination_by n.toNat
decreasing_by omega

theorem scan_prime (rem d:Int) (hd:2≤d)
    (hs:∀p,AUXLib.Prime.prime p → 2≤p ∧ p<d → ¬p∣rem) (hdiv:d∣rem):AUXLib.Prime.prime d := by
  classical
  by_contra hp
  obtain ⟨p,hp',hpd⟩:=prime_factor d (by omega)
  have hb:=Int.le_of_dvd (by omega:0<d) hpd
  have hp2:=AUXLib.Prime.prime_ge_2 p hp'
  have hne:p≠d:=by intro he;subst p;exact hp hp'
  exact hs p hp' (by omega) (dvd_trans hpd hdiv)

theorem power_cap (p e:Int) (hp:2≤p) (he:0≤e) (hb:Z.pow p e≤1000000000):e≤29 := by
  by_contra hbad
  have hl:(2:Int)^30≤Z.pow p e:=by
    rw[Seq.pow_nat p e he]
    calc
      (2:Int)^30≤p^30:=pow_le_pow_left₀ (by omega) hp _
      _≤p^e.toNat:=pow_le_pow_right₀ (by omega) (by omega)
  norm_num at hl;omega

theorem product_lower (xs:List Int) (h:∀x∈xs,2≤x):2^xs.length≤xs.prod := by
  induction xs with
  | nil=>exact le_refl _
  | cons x xs ih=>
    have hx:=h x List.mem_cons_self
    have ht:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy))
    have hn:0≤(2:Int)^xs.length:=pow_nonneg (by omega) _
    rw[List.length_cons,pow_succ,List.prod_cons];nlinarith

theorem profile_lower (ps es:List Int) (hp:PrimeExponentProfile ps es):Z.pow 2 (Zlength ps)≤FactorPower ps es := by
  have hh:=product_lower ((SumLib.Zrange 0 (Zlength ps)).map (fun i=>Z.pow (Znth i ps 1) (Znth i es 0))) (by
    intro x hx;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    have hb:=(SumLib.In_Zrange _ _ _).mpr hi
    have hpr:=(Forall_Znth AUXLib.Prime.prime 1 ps).mp hp.2.2.1 i hb
    have hp2:=AUXLib.Prime.prime_ge_2 _ hpr
    have he:=hp.2.2.2 i (by rw[←hp.1];exact hb)
    rw[Seq.pow_nat _ _ (by omega)]
    calc
      2≤Znth i ps 1:=hp2
      _=(Znth i ps 1)^1:=by rw[_root_.pow_one]
      _≤(Znth i ps 1)^(Znth i es 0).toNat:=pow_le_pow_right₀ (by omega) (by omega))
  have hl:((SumLib.Zrange 0 (Zlength ps)).map (fun i=>Z.pow (Znth i ps 1) (Znth i es 0))).length=ps.length:=by
    rw[List.length_map]
    have he:=range_len 0 (Zlength ps) (Zlength_nonneg ps)
    change ((SumLib.Zrange 0 (Zlength ps)).length:Int)=(ps.length:Int)-0 at he
    omega
  rw[hl] at hh
  simpa only[Seq.pow_nat 2 (Zlength ps) (Zlength_nonneg ps)] using hh

theorem profile_positive (ps es:List Int) (hp:PrimeExponentProfile ps es):1≤FactorPower ps es := by
  have hl:=profile_lower ps es hp
  have hh:=Seq.pow_positive 2 (Zlength ps) (by omega) (Zlength_nonneg ps)
  omega

theorem profile_capacity (orig rem:Int) (ps es:List Int) (hn:orig≤1000000000) (hr:1≤rem)
    (hp:PrimeExponentProfile ps es) (he:orig=rem*FactorPower ps es):Zlength ps≤29 := by
  have hl:=profile_lower ps es hp
  have hf:=profile_positive ps es hp
  exact power_cap 2 (Zlength ps) (by omega) (Zlength_nonneg ps) (by nlinarith)

theorem scan_initial (orig:Int) (hn:2≤orig ∧ orig≤1000000000):FactorScan orig orig 2 [] [] := by
  refine ⟨hn,by omega,by omega,by decide,⟨rfl,List.nodup_nil,Forall.nil,by intro i hi;change 0≤i ∧ i<0 at hi;omega⟩,Forall.nil,?_,?_⟩
  · change orig=orig*1;omega
  · intro p hp hb;omega

theorem extract_initial (orig rem d:Int) (ps es:List Int) (h:FactorScan orig rem d ps es)
    (hd:Z.rem rem d=0) (hs:d*d≤rem):ExtractionScale rem d 0 ∧ FactorExtract orig rem d ps es 0 := by
  obtain ⟨hn,hr,hdb,hcap,hp,hbefore,he,hscan⟩:=h
  have hdiv:d∣rem:=by rw[Seq.rem_eq_mod rem d (by omega)] at hd;exact Int.dvd_of_emod_eq_zero hd
  have hprime:=scan_prime rem d hdb.1 hscan hdiv
  have hz:Z.pow d 0=1:=rfl
  refine ⟨?_,hn,hr,hdb,hcap,hp,hbefore,hprime,by omega,?_,hscan,fun _=>hdiv⟩
  · change d*d≤rem*Z.pow d 0;rw[hz,mul_one];exact hs
  · rw[hz,mul_one];exact he

theorem extract_step (orig rem d:Int) (ps es:List Int) (e:Int) (h:FactorExtract orig rem d ps es e)
    (hs:ExtractionScale rem d e) (hd:Z.rem rem d=0):
    ExtractionScale (Z.quot rem d) d (e+1) ∧ FactorExtract orig (Z.quot rem d) d ps es (e+1) := by
  obtain ⟨hn,hr,hdb,hcap,hp,hbefore,hprime,heb,he,hscan,hzero⟩:=h
  have hdiv:d∣rem:=by rw[Seq.rem_eq_mod rem d (by omega)] at hd;exact Int.dvd_of_emod_eq_zero hd
  have hq:1≤rem/d:=Int.ediv_pos_of_pos_of_dvd (by omega) (by omega) hdiv
  have hql:rem/d≤rem:=Int.ediv_le_self d (by omega)
  have hquot:Z.quot rem d=rem/d:=Seq.quotient_eq_div rem d (by omega)
  have hmul:rem/d*d=rem:=Int.ediv_mul_cancel hdiv
  have hscale:=Seq.extract_scale rem d e hr.1 hdb.1 heb.1 hd
  have hf:=profile_positive ps es hp
  have hpow:=Seq.pow_positive d (e+1) (by omega) (by omega)
  have heq:orig=Z.quot rem d*Z.pow d (e+1)*FactorPower ps es:=by rw[hscale];exact he
  have hbound:Z.pow d (e+1)≤orig:=by
    rw[hquot] at heq
    have hqp:0≤rem/d*Z.pow d (e+1):=mul_nonneg (by omega) (by omega)
    calc
      Z.pow d (e+1)≤rem/d*Z.pow d (e+1):=by nlinarith
      _≤rem/d*Z.pow d (e+1)*FactorPower ps es:=by nlinarith
      _=orig:=heq.symm
  have hecap:=power_cap d (e+1) hdb.1 (by omega) (by omega)
  refine ⟨?_,hn,by rw[hquot];omega,hdb,hcap,hp,hbefore,hprime,by omega,heq,?_,by omega⟩
  · change d*d≤Z.quot rem d*Z.pow d (e+1);rw[hscale];exact hs
  · intro p hpr hpb hpd
    rw[hquot] at hpd
    exact hscan p hpr hpb (dvd_trans hpd ⟨d,hmul.symm⟩)

theorem profile_append (ps es:List Int) (p e:Int) (hp:PrimeExponentProfile ps es)
    (hpr:AUXLib.Prime.prime p) (hbefore:Forall (fun q=>2≤q ∧ q<p) ps) (heb:1≤e ∧ e≤30):
    PrimeExponentProfile (ps++[p]) (es++[e]) := by
  refine ⟨by rw[Seq.length_snoc,Seq.length_snoc,hp.1],?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hp.2.1,List.nodup_singleton p,?_⟩
    intro x hx y hy
    have hy':y=p:=List.mem_singleton.mp hy
    subst y;exact ne_of_lt (hbefore.mem hx).2
  · apply Forall.iff_forall_mem.mpr;intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact hp.2.2.1.mem hq
    · have heq:q=p:=List.mem_singleton.mp hq
      exact heq.symm ▸ hpr
  · intro i hi;rw[Seq.length_snoc] at hi
    by_cases hb:i<Zlength es
    · rw[Seq.read_append_left 0 es [e] i (by omega)];exact hp.2.2.2 i (by omega)
    · have heq:i=Zlength es:=by omega
      rw[heq,Seq.read_last];exact heb

theorem scan_skip (orig rem d:Int) (ps es:List Int) (h:FactorScan orig rem d ps es)
    (hd:Z.rem rem d≠0) (hs:d*d≤rem):FactorScan orig rem (d+1) ps es := by
  obtain ⟨hn,hr,hdb,hcap,hp,hbefore,he,hscan⟩:=h
  refine ⟨hn,hr,by constructor <;> nlinarith,hcap,hp,?_,he,?_⟩
  · apply Forall.iff_forall_mem.mpr;intro p hp
    have hh:=hbefore.mem hp;omega
  · intro p hpr hb hdiv
    by_cases hlt:p<d
    · exact hscan p hpr (by omega) hdiv
    · have heq:p=d:=by omega
      subst p;apply hd
      rw[Seq.rem_eq_mod rem d (by omega)];exact Int.emod_eq_zero_of_dvd hdiv

theorem extract_finish (orig rem d:Int) (ps es:List Int) (e:Int) (h:FactorExtract orig rem d ps es e)
    (hs:ExtractionScale rem d e) (hd:Z.rem rem d≠0):FactorScan orig rem (d+1) (ps++[d]) (es++[e]) := by
  obtain ⟨hn,hr,hdb,hcap,hp,hbefore,hprime,heb,he,hscan,hzero⟩:=h
  have hnd:¬d∣rem:=by intro hdiv;apply hd;rw[Seq.rem_eq_mod rem d (by omega)];exact Int.emod_eq_zero_of_dvd hdiv
  have he1:1≤e:=by by_contra hbad;exact hnd (hzero (by omega))
  have hprof:=profile_append ps es d e hp hprime hbefore ⟨he1,heb.2⟩
  have hprod:orig=rem*FactorPower (ps++[d]) (es++[e]):=by
    change orig=rem*Seq.FactorProfileProduct (ps++[d]) (es++[e])
    rw[Seq.product_append ps es d e hp.1]
    change orig=rem*(FactorPower ps es*Z.pow d e)
    nlinarith[he]
  have hf:=profile_positive ps es hp
  have hpow:=Seq.pow_positive d e (by omega) (by omega)
  have hdb':2≤d+1 ∧ d+1≤orig:=by
    change d*d≤rem*Z.pow d e at hs
    have hmul:0≤rem*Z.pow d e:=mul_nonneg (by omega) (by omega)
    have hle:rem*Z.pow d e≤orig:=by nlinarith
    constructor <;> nlinarith
  refine ⟨hn,hr,hdb',profile_capacity orig rem _ _ hn.2 hr.1 hprof hprod,hprof,?_,hprod,?_⟩
  · apply Forall.iff_forall_mem.mpr;intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · have hb:=hbefore.mem hp;omega
    · have heq:p=d:=List.mem_singleton.mp hp;omega
  · intro p hpr hb hdiv
    by_cases hlt:p<d
    · exact hscan p hpr (by omega) hdiv
    · have heq:p=d:=by omega
      subst p;exact hnd hdiv

theorem remaining_prime (rem d:Int) (hr:1<rem) (hd:2≤d) (hs:rem<d*d)
    (hscan:∀p,AUXLib.Prime.prime p → 2≤p ∧ p<d → ¬p∣rem):AUXLib.Prime.prime rem := by
  classical
  by_contra hnp
  obtain ⟨a,ha,had⟩:=AUXLib.Prime.not_prime_divide rem hr hnp
  obtain ⟨b,he⟩:=(Z.divide_iff_dvd a rem).mp had
  have hb:2≤b:=by nlinarith
  obtain ⟨p,hp,hpa⟩:=prime_factor a ha.1
  obtain ⟨q,hq,hqb⟩:=prime_factor b (by omega)
  have hp2:=AUXLib.Prime.prime_ge_2 p hp
  have hq2:=AUXLib.Prime.prime_ge_2 q hq
  have hpdiv:p∣rem:=dvd_trans hpa ((Z.divide_iff_dvd a rem).mp had)
  have hqdiv:q∣rem:=dvd_trans hqb ⟨a,by nlinarith[he]⟩
  have hpd:d≤p:=by by_contra hc;exact hscan p hp (by omega) hpdiv
  have hqd:d≤q:=by by_contra hc;exact hscan q hq (by omega) hqdiv
  have hpa':p≤a:=Int.le_of_dvd (by omega) hpa
  have hqb':q≤b:=Int.le_of_dvd (by omega) hqb
  nlinarith

theorem scan_complete_one (orig d:Int) (ps es:List Int) (h:FactorScan orig 1 d ps es):PrimeFactorization orig ps es := by
  obtain ⟨hn,_,_,hcap,hp,_,he,_⟩:=h
  exact ⟨hn,by omega,hp,by simpa only[one_mul] using he⟩

theorem scan_complete_prime (orig rem d:Int) (ps es:List Int) (h:FactorScan orig rem d ps es)
    (hr1:1<rem) (hs:rem<d*d):PrimeFactorization orig (ps++[rem]) (es++[1]) := by
  obtain ⟨hn,hr,hdb,hcap,hp,hbefore,he,hscan⟩:=h
  have hprime:=remaining_prime rem d hr1 hdb.1 hs hscan
  have hrd:d≤rem:=by by_contra hc;exact hscan rem hprime (by omega) (dvd_refl _)
  have hbefore':Forall (fun p=>2≤p ∧ p<rem) ps:=Forall.iff_forall_mem.mpr (by intro p hp;have hb:=hbefore.mem hp;omega)
  have hprof:=profile_append ps es rem 1 hp hprime hbefore' (by omega)
  have hprod:orig=FactorPower (ps++[rem]) (es++[1]):=by
    change orig=Seq.FactorProfileProduct (ps++[rem]) (es++[1])
    rw[Seq.product_append ps es rem 1 hp.1,Seq.pow_one]
    change orig=FactorPower ps es*rem;nlinarith[he]
  have hcap':=profile_capacity orig 1 _ _ hn.2 (by omega) hprof (by rw[one_mul];exact hprod)
  exact ⟨hn,by omega,hprof,hprod⟩

theorem maximum_initial (es:List Int):PrefixMaximum es 0 0 := by
  refine ⟨⟨by omega,Zlength_nonneg es⟩,by omega,by intro i hi;omega,by omega,by intro h;omega⟩

theorem maximum_step (ps es:List Int) (i mx:Int) (hp:PrimeExponentProfile ps es)
    (hi:0≤i ∧ i<Zlength es) (hm:PrefixMaximum es i mx):PrefixMaximum es (i+1) (max mx (Znth i es 0)) := by
  have hb:=hp.2.2.2 i hi
  refine ⟨by omega,⟨le_trans hm.2.1.1 (le_max_left _ _),max_le hm.2.1.2 hb.2⟩,?_,by omega,?_⟩
  · intro j hj
    by_cases he:j=i
    · subst j;exact le_max_right _ _
    · exact le_trans (hm.2.2.1 j (by omega)) (le_max_left _ _)
  · intro hpos
    rcases le_total mx (Znth i es 0) with hle|hle
    · exact ⟨i,by omega,by omega,(max_eq_right hle).symm⟩
    · have hi0:0<i:=by
        by_contra hc;have hz:=hm.2.2.2.1 (by omega);omega
      obtain ⟨j,hj,hj',he⟩:=hm.2.2.2.2 hi0
      exact ⟨j,hj,by omega,he.trans (max_eq_left hle).symm⟩

theorem range_split (lo mid hi:Int) (h:lo≤mid ∧ mid≤hi):SumLib.Zrange lo hi=SumLib.Zrange lo mid++SumLib.Zrange mid hi := by
  unfold SumLib.Zrange
  rw[show (hi-lo).toNat=(mid-lo).toNat+(hi-mid).toNat by omega,SumLib.Zrange_aux_app]
  have he:lo+Int.ofNat (mid-lo).toNat=mid:=by change lo+((mid-lo).toNat:Int)=mid;omega
  rw[he]

def prefixList (ps es:List Int) (k upto:Int):List Int:=
  ((SumLib.Zrange 0 upto).filter (fun i=>decide (k≤Znth i es 0))).map (fun i=>Znth i ps 1)
def prefixSet (ps es:List Int) (k upto:Int):Finset Int:=(prefixList ps es k upto).toFinset

theorem prefix_sublist (ps es:List Int) (k upto:Int) (hu:0≤upto ∧ upto≤Zlength ps):(prefixList ps es k upto).Sublist ps := by
  have hsub:(SumLib.Zrange 0 upto).Sublist (SumLib.Zrange 0 (Zlength ps)):=by
    rw[range_split 0 upto (Zlength ps) hu];exact List.sublist_append_left _ _
  have hh: (prefixList ps es k upto).Sublist ((SumLib.Zrange 0 (Zlength ps)).map (fun i=>Znth i ps 1)):=
    (List.filter_sublist.trans hsub).map _
  rw[indices_map] at hh;exact hh

theorem prefix_mem (ps es:List Int) (k upto p:Int):p∈prefixSet ps es k upto ↔
    ∃i,0≤i ∧ i<upto ∧ k≤Znth i es 0 ∧ Znth i ps 1=p := by
  constructor
  · intro hp
    obtain ⟨i,hi,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨hr,hk⟩:=List.mem_filter.mp hi
    have hb:=(SumLib.In_Zrange 0 upto i).mpr hr
    exact ⟨i,hb.1,hb.2,of_decide_eq_true hk,he⟩
  · rintro ⟨i,hi,hi',hk,he⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨(SumLib.In_Zrange _ _ _).mp ⟨hi,hi'⟩,decide_eq_true hk⟩,he⟩)

theorem prefix_subset (ps es:List Int) (k upto:Int) (hu:upto≤Zlength ps):prefixSet ps es k upto⊆layerSet ps es k := by
  intro p hp
  obtain ⟨i,hi,hi',hk,he⟩:=(prefix_mem ps es k upto p).mp hp
  exact (layer_mem ps es k p).mpr ⟨i,hi,by omega,hk,he⟩

theorem prefix_product (ps es:List Int) (k upto:Int) (hp:ps.Nodup) (hu:0≤upto ∧ upto≤Zlength ps):
    rowProduct (prefixSet ps es k upto)=LayerPrefixValue ps es k upto := by
  change (∏p∈(prefixList ps es k upto).toFinset,p)=LayerPrefixValue ps es k upto
  rw[List.prod_toFinset (fun p:Int=>p) (hp.sublist (prefix_sublist ps es k upto hu)),identity_map]
  unfold LayerPrefixValue
  rw[List.prod_map_ite]
  simp only[List.map_const',List.prod_replicate,one_pow,mul_one]
  rfl

theorem row_product_subset (s t:Finset Int) (h:s⊆t) (hg:rowGood t):rowProduct s≤rowProduct t := by
  have hs:=row_product_pos s (fun p hp=>hg p (h hp))
  have hd:=row_product_pos (t\s) (fun p hp=>hg p (Finset.mem_sdiff.mp hp).1)
  have he:rowProduct (t\s)*rowProduct s=rowProduct t:=Finset.prod_sdiff h
  nlinarith

theorem profile_index_injective (ps:List Int) (hnd:ps.Nodup) (i j:Int)
    (hi:0≤i ∧ i<Zlength ps) (hj:0≤j ∧ j<Zlength ps) (he:Znth i ps 1=Znth j ps 1):i=j := by
  have hm:((SumLib.Zrange 0 (Zlength ps)).map (fun i=>Znth i ps 1)).Nodup:=by rw[indices_map];exact hnd
  exact List.inj_on_of_nodup_map hm ((SumLib.In_Zrange _ _ _).mp hi) ((SumLib.In_Zrange _ _ _).mp hj) he

theorem layer_value_bound (orig:Int) (ps es:List Int) (k:Int) (hf:PrimeFactorization orig ps es):
    1≤LayerValue ps es k ∧ LayerValue ps es k≤orig := by
  have hg:rowGood (layerSet ps es k):=fun p hp=>AUXLib.Prime.prime_ge_2 p (layer_prime ps es k hf.2.2.1.2.2.1 p hp)
  have hpos:=row_product_pos _ hg
  have hsub:layerSet ps es k⊆ps.toFinset:=by
    intro p hp;exact List.mem_toFinset.mpr ((layer_sublist ps es k).subset (List.mem_toFinset.mp hp))
  have hall:rowGood ps.toFinset:=fun p hp=>AUXLib.Prime.prime_ge_2 p (hf.2.2.1.2.2.1.mem (List.mem_toFinset.mp hp))
  have hsmall:=row_product_subset _ _ hsub hall
  have hps:rowProduct ps.toFinset≤FactorPower ps es:=by
    have he:rowProduct ps.toFinset=ps.prod:=by simpa only[rowProduct,identity_map] using List.prod_toFinset (fun p:Int=>p) hf.2.2.1.2.1
    rw[he]
    conv_lhs=>rw[←indices_map ps]
    change ((SumLib.Zrange 0 (Zlength ps)).map (fun i=>Znth i ps 1)).prod≤FactorPower ps es
    have aux:∀xs:List Int,(∀i∈xs,1≤Znth i ps 1 ∧ Znth i ps 1≤Z.pow (Znth i ps 1) (Znth i es 0)) →
        (xs.map (fun i=>Znth i ps 1)).prod≤(xs.map (fun i=>Z.pow (Znth i ps 1) (Znth i es 0))).prod:=by
      intro xs;induction xs with
      | nil=>intro _;exact le_refl _
      | cons i xs ih=>
        intro h
        have hi:=h i List.mem_cons_self
        have ht:=ih (fun j hj=>h j (List.mem_cons_of_mem i hj))
        have hxp:0≤(xs.map (fun j=>Znth j ps 1)).prod:=List.prod_nonneg (by intro x hx;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx;have hh:=h j (List.mem_cons_of_mem i hj);omega)
        simp only[List.map_cons,List.prod_cons];nlinarith
    apply aux
    intro i hi
    have hb:=(SumLib.In_Zrange _ _ _).mpr hi
    have hp:=AUXLib.Prime.prime_ge_2 _ ((Forall_Znth _ 1 ps).mp hf.2.2.1.2.2.1 i hb)
    have he:=hf.2.2.1.2.2.2 i (by rw[←hf.2.2.1.1];exact hb)
    refine ⟨by omega,?_⟩
    rw[Seq.pow_nat _ _ (by omega)]
    calc
      Znth i ps 1=(Znth i ps 1)^1:=by rw[_root_.pow_one]
      _≤(Znth i ps 1)^(Znth i es 0).toNat:=pow_le_pow_right₀ (by omega) (by omega)
  rw[layer_product ps es k hf.2.2.1.2.1] at hpos hsmall
  exact ⟨hpos,by rw[hf.2.2.2];omega⟩

theorem layer_prefix_state (orig:Int) (ps es:List Int) (k upto:Int) (hf:PrimeFactorization orig ps es)
    (hk:1≤k ∧ k≤30) (hu:0≤upto ∧ upto≤Zlength ps):LayerProductPrefix orig ps es k upto (LayerPrefixValue ps es k upto) := by
  have hg:rowGood (layerSet ps es k):=fun p hp=>AUXLib.Prime.prime_ge_2 p (layer_prime ps es k hf.2.2.1.2.2.1 p hp)
  have hsub:=prefix_subset ps es k upto hu.2
  have hpos:=row_product_pos (prefixSet ps es k upto) (fun p hp=>hg p (hsub hp))
  have hb:=row_product_subset _ _ hsub hg
  have hfull:=layer_value_bound orig ps es k hf
  have he:=prefix_product ps es k upto hf.2.2.1.2.1 hu
  rw[he,layer_product ps es k hf.2.2.1.2.1] at hb
  rw[he] at hpos
  refine ⟨hf,hk,hu,rfl,⟨hpos,by omega⟩,?_⟩
  intro i hi hki
  have hip:0≤i ∧ i<Zlength ps:=by omega
  have hin:Znth i ps 1∈layerSet ps es k:=(layer_mem ps es k _).mpr ⟨i,hip.1,hip.2,hki,rfl⟩
  have hnot:Znth i ps 1∉prefixSet ps es k upto:=by
    intro hh;obtain ⟨j,hj,hj',_,heq⟩:=(prefix_mem ps es k upto _).mp hh
    have hij:=profile_index_injective ps hf.2.2.1.2.1 j i (by omega) hip heq;omega
  have hsub':insert (Znth i ps 1) (prefixSet ps es k upto)⊆layerSet ps es k:=Finset.insert_subset hin hsub
  have hbound:=row_product_subset _ _ hsub' hg
  have hiprod:rowProduct (insert (Znth i ps 1) (prefixSet ps es k upto))=Znth i ps 1*rowProduct (prefixSet ps es k upto):=Finset.prod_insert hnot
  rw[hiprod,he,layer_product ps es k hf.2.2.1.2.1] at hbound
  nlinarith

theorem layer_prefix_step (ps es:List Int) (k i:Int) (hi:0≤i):
    LayerPrefixValue ps es k (i+1)=LayerPrefixValue ps es k i*(if k≤Znth i es 0 then Znth i ps 1 else 1) := by
  unfold LayerPrefixValue
  rw[range_snoc 0 i hi,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]

theorem layer_product_initial (orig:Int) (ps es:List Int) (k:Int) (hf:PrimeFactorization orig ps es)
    (hk:1≤k ∧ k≤30):LayerProductPrefix orig ps es k 0 1 :=
  layer_prefix_state orig ps es k 0 hf hk ⟨by omega,Zlength_nonneg ps⟩

theorem layer_product_step (orig:Int) (ps es:List Int) (k i prod:Int)
    (h:LayerProductPrefix orig ps es k i prod) (hi:i<Zlength ps):
    LayerProductPrefix orig ps es k (i+1) (prod*(if k≤Znth i es 0 then Znth i ps 1 else 1)) := by
  have hh:=layer_prefix_state orig ps es k (i+1) h.1 h.2.1 (by have hb:=h.2.2.1;omega)
  rw[layer_prefix_step ps es k i h.2.2.1.1,←h.2.2.2.1] at hh
  exact hh

theorem layer_range_nonneg (orig:Int) (ps es:List Int) (lo hi:Int) (hf:PrimeFactorization orig ps es) (h:lo≤hi):
    0≤SumLib.sum (fun i=>lo≤i ∧ i<hi) (LayerValue ps es) := by
  have hh:=SumLib.sum_Z_range_lower_bound lo hi (LayerValue ps es) 0 h (by
    intro i hi;have hb:=layer_value_bound orig ps es i hf;omega)
  simpa only[mul_zero] using hh

theorem layer_partial_bound (orig:Int) (ps es:List Int) (mx next:Int) (hf:PrimeFactorization orig ps es)
    (hm:MaximumExponent es mx) (hn:1≤next ∧ next≤mx+1):
    0≤sum_range 1 (next-1) (LayerValue ps es) ∧ sum_range 1 (next-1) (LayerValue ps es)≤orig := by
  have ht:=layer_total_bound orig ps es mx hf hm
  have hsplit:=SumLib.sum_Z_range_split 1 next (mx+1) (LayerValue ps es) hn
  have hp:=layer_range_nonneg orig ps es 1 next hf hn.1
  have hs:=layer_range_nonneg orig ps es next (mx+1) hf hn.2
  unfold sum_range at ht ⊢
  rw[Int.sub_add_cancel]
  omega

theorem layer_sum_step_eq (ps es:List Int) (k:Int) (hk:1≤k):
    sum_range 1 k (LayerValue ps es)=sum_range 1 (k-1) (LayerValue ps es)+LayerValue ps es k := by
  unfold sum_range
  rw[Int.sub_add_cancel]
  exact SumLib.sum_Z_range_extend_right 1 k (LayerValue ps es) hk

theorem layer_sum_state (orig:Int) (ps es:List Int) (mx next:Int) (hf:PrimeFactorization orig ps es)
    (hm:MaximumExponent es mx) (hn:1≤next ∧ next≤mx+1):
    LayerSumPrefix orig ps es mx next (sum_range 1 (next-1) (LayerValue ps es)) := by
  refine ⟨hf,hm,hn,rfl,layer_partial_bound orig ps es mx next hf hm hn,?_⟩
  intro hk
  have hb:=layer_partial_bound orig ps es mx (next+1) hf hm (by omega)
  rw[Int.add_sub_cancel,layer_sum_step_eq ps es next hn.1] at hb
  exact hb.2

theorem layer_sum_initial (orig:Int) (ps es:List Int) (mx:Int) (hf:PrimeFactorization orig ps es)
    (hm:MaximumExponent es mx):LayerSumPrefix orig ps es mx 1 0 := by
  have hb:=maximum_positive orig ps es mx hf hm
  have hh:=layer_sum_state orig ps es mx 1 hf hm (by omega)
  have he:sum_range 1 (1-1) (LayerValue ps es)=0:=SumLib.sum_Z_range_empty 1 1 _ (le_refl _)
  rw[he] at hh;exact hh

theorem layer_sum_step (orig:Int) (ps es:List Int) (mx next total:Int)
    (h:LayerSumPrefix orig ps es mx next total) (hn:next≤mx):
    LayerSumPrefix orig ps es mx (next+1) (total+LayerValue ps es next) := by
  have hh:=layer_sum_state orig ps es mx (next+1) h.1 h.2.1 (by have hb:=h.2.2.1;omega)
  rw[Int.add_sub_cancel,layer_sum_step_eq ps es next h.2.2.1.1,←h.2.2.2.1] at hh
  exact hh

theorem layer_sum_complete (orig:Int) (ps es:List Int) (mx total:Int)
    (h:LayerSumPrefix orig ps es mx (mx+1) total):FactorizationAnswer orig ps es total := by
  exact ⟨h.1,mx,h.2.1,by simpa only[Int.add_sub_cancel] using h.2.2.2.1,h.2.2.2.2.1⟩

theorem answer_spec (orig:Int) (ps es:List Int) (mx total:Int)
    (hc:LayerOptimalityCertificate orig ps es mx) (h:LayerSumPrefix orig ps es mx (mx+1) total):Spec orig total := by
  have he:total=sum_range 1 mx (LayerValue ps es):=by simpa only[Int.add_sub_cancel] using h.2.2.2.1
  rw[he];exact hc

theorem increment_last (es:List Int) (e:Int):
    replace_Znth (Zlength es) (Znth (Zlength es) (es++[e]) 0+1) (es++[e])=es++[e+1] := by
  rw[Seq.read_last,replace_Znth_app_r _ _ es [e] (le_refl _),replace_Znth_nothing _ es _ (le_refl _),Int.sub_self]
  rfl

theorem factorization_length_positive (orig:Int) (ps es:List Int) (hf:PrimeFactorization orig ps es):1≤Zlength ps := by
  cases ps with
  | nil=>exact False.elim (factorization_nonempty orig [] es hf rfl)
  | cons p ps=>rw[Zlength_cons];have hh:=Zlength_nonneg ps;omega

theorem profile_prime_read (ps es:List Int) (i:Int) (hp:PrimeExponentProfile ps es) (hi:0≤i ∧ i<Zlength ps):
    2≤Znth i ps 0 ∧ Znth i ps 0=Znth i ps 1 := by
  have he:=Znth_indep ps i 0 1 hi
  have hp':=(Forall_Znth AUXLib.Prime.prime 1 ps).mp hp.2.2.1 i hi
  exact ⟨by rw[he];exact AUXLib.Prime.prime_ge_2 _ hp',he⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P019_1787B_number_factorization_lib
