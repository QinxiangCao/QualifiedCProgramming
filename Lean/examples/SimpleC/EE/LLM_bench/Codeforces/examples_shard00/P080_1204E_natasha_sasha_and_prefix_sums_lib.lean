import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.NormNum.Prime
import SimpleC.SL.LeanPrinterPrelude
import MaxMinLib.MaxMin
import SumLib.Sum
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Choose.Basic
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P080_1204E_natasha_sasha_and_prefix_sums_lib
open AUXLib MaxMinLib
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
noncomputable local instance (P:Prop):Decidable P:=Classical.propDecidable P

def MaximalPrefixSum (a:List Int) (v:Int):Prop:=
  max_value_of_subset (· ≤ ·) (fun i:Int=>0 ≤ i ∧ i<Zlength a+1)
    (fun i=>(sublist 0 i a).foldr (·+·) 0) v
def IsSign (x:Int):Prop:=(-1 ≤ x ∧ x<2) ∧ (x= -1 ∨ x=1)
def Zmap_range {A:Type} (f:Int → A) (n:Int):List A:=
  (List.range n.toNat).map (fun (i:Nat)=>f (i:Int))
def IsArrayMaximumCandidate (n m:Int) (q:List Int×Int):Prop:=
  q.1.Perm (Zmap_range (fun _=>1) n++Zmap_range (fun _=> -1) m) ∧ MaximalPrefixSum q.1 q.2
def Candidate (n m:Int) (q:List Int×Int):Prop:=
  ((Zlength q.1=n+m ∧ List.Forall IsSign q.1) ∧ (0 ≤ q.2 ∧ q.2<n+1)) ∧ IsArrayMaximumCandidate n m q
def Pre (n m:Int):Prop:=(0 ≤ n ∧ n ≤ 2000) ∧ (0 ≤ m ∧ m ≤ 2000)

def peak : List Int → Int
  | []=>0
  | h::t=>max 0 (h+peak t)
def words : Nat → Nat → List (List Int)
  | 0,m=>[List.replicate m (-1)]
  | n+1,0=>[List.replicate (n+1) 1]
  | n+1,m+1=>(words n (m+1)).map (1::·)++(words (n+1) m).map ((-1)::·)
termination_by n m=>n+m

theorem peak_nonneg (a:List Int):0 ≤ peak a:=by
  cases a with
  | nil=>exact Int.le_refl _
  | cons h t=>exact le_max_left _ _
theorem peak_prefix (a:List Int):
  (∃i:Nat,i ≤ a.length ∧ (a.take i).sum=peak a) ∧
  (∀i:Nat,i ≤ a.length → (a.take i).sum ≤ peak a):=by
  induction a with
  | nil=>exact ⟨⟨0,by omega,rfl⟩,fun i hi=>by simp only[List.take_nil,List.sum_nil,peak];omega⟩
  | cons h t ih=>
    obtain ⟨⟨j,hj,he⟩,hb⟩:=ih
    constructor
    · by_cases hp:0 ≤ h+peak t
      · refine ⟨j+1,by simp only[List.length_cons];omega,?_⟩
        simp only[List.take_succ_cons,List.sum_cons,he,peak,max_eq_right hp]
      · refine ⟨0,by omega,?_⟩
        simp only[List.take_zero,List.sum_nil,peak,max_eq_left (by omega: h+peak t ≤ 0)]
    · intro i hi
      cases i with
      | zero=>simpa only[List.take_zero,List.sum_nil] using peak_nonneg (h::t)
      | succ i=>
        have ht:=hb i (by simp only[List.length_cons] at hi;omega)
        simp only[List.take_succ_cons,List.sum_cons,peak]
        exact le_trans (by omega) (le_max_right _ _)
theorem prefix_sum (a:List Int) (i:Int):
  (sublist 0 i a).foldr (·+·) 0=(a.take i.toNat).sum:=by
  rfl
theorem peak_spec (a:List Int):MaximalPrefixSum a (peak a):=by
  obtain ⟨⟨j,hj,he⟩,hb⟩:=peak_prefix a
  refine ⟨(j:Int),⟨?_,?_⟩,?_⟩
  · change 0 ≤ (j:Int) ∧ (j:Int)<(a.length:Int)+1;omega
  · intro i hi
    change 0 ≤ i ∧ i<(a.length:Int)+1 at hi
    change (a.take i.toNat).sum ≤ (a.take (j:Int).toNat).sum
    simpa only[Int.toNat_natCast,he] using hb i.toNat (by omega)
  · change (a.take (j:Int).toNat).sum=peak a
    simpa only[Int.toNat_natCast] using he
theorem maximum_unique (a:List Int) (u v:Int)
    (hu:MaximalPrefixSum a u) (hv:MaximalPrefixSum a v):u=v:=by
  obtain ⟨i,⟨hi,hb⟩,he⟩:=hu
  obtain ⟨j,⟨hj,hc⟩,hf⟩:=hv
  have h1:=hb j hj;have h2:=hc i hi;omega
theorem maximum_iff (a:List Int) (v:Int):MaximalPrefixSum a v↔v=peak a:=
  ⟨fun h=>maximum_unique a v _ h (peak_spec a),fun h=>h ▸ peak_spec a⟩
theorem map_constant (v n:Int):Zmap_range (fun _=>v) n=List.replicate n.toNat v:=by
  simp only[Zmap_range,List.map_const',List.length_range]

theorem perm_axis (a:List Int) (v:Int) (n:Nat):
    a.Perm (List.replicate n v)↔a=List.replicate n v:=by
  exact List.perm_replicate
theorem perm_plus (a:List Int) (n m:Nat):
  (1::a).Perm (List.replicate (n+1) 1++List.replicate m (-1))↔
  a.Perm (List.replicate n 1++List.replicate m (-1)):=by
  simp only[List.replicate_succ,List.cons_append,List.perm_cons]
theorem perm_minus (a:List Int) (n m:Nat):
  ((-1)::a).Perm (List.replicate n 1++List.replicate (m+1) (-1))↔
  a.Perm (List.replicate n 1++List.replicate m (-1)):=by
  have h:(List.replicate n 1++List.replicate (m+1) (-1)).Perm
      ((-1)::(List.replicate n 1++List.replicate m (-1))):=by
    exact List.perm_middle
  exact ⟨fun ha=>List.Perm.cons_inv ((ha.trans h)),fun ha=>(ha.cons (-1)).trans h.symm⟩
theorem words_mem (n m:Nat) (a:List Int):
  a∈words n m↔a.Perm (List.replicate n 1++List.replicate m (-1)):=by
  induction n generalizing m a with
  | zero=>simp only[words,List.replicate_zero,List.nil_append,List.mem_singleton,perm_axis]
  | succ n ih=>
    induction m generalizing a with
    | zero=>simp only[words,List.replicate_zero,List.append_nil,List.mem_singleton,perm_axis]
    | succ m ihm=>
      rw[words,List.mem_append]
      constructor
      · intro ha
        rcases ha with ha|ha
        · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp ha
          exact (perm_plus t n (m+1)).mpr ((ih (m+1) t).mp ht)
        · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp ha
          exact (perm_minus t (n+1) m).mpr ((ihm t).mp ht)
      · intro ha
        cases a with
        | nil=>have hl:=ha.length_eq;simp only[List.length_nil,List.length_append,List.length_replicate] at hl;omega
        | cons h t=>
          have hh:=ha.subset List.mem_cons_self
          have hs:h=1 ∨ h= -1:=by
            rcases List.mem_append.mp hh with hh|hh
            · exact Or.inl (List.eq_of_mem_replicate hh)
            · exact Or.inr (List.eq_of_mem_replicate hh)
          rcases hs with rfl|rfl
          · exact Or.inl (List.mem_map.mpr ⟨t,(ih (m+1) t).mpr ((perm_plus t n (m+1)).mp ha),rfl⟩)
          · exact Or.inr (List.mem_map.mpr ⟨t,(ihm t).mpr ((perm_minus t (n+1) m).mp ha),rfl⟩)
theorem words_nodup (n m:Nat):(words n m).Nodup:=by
  induction n generalizing m with
  | zero=>simp only[words,List.nodup_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_self]
  | succ n ih=>
    induction m with
    | zero=>simp only[words,List.nodup_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_self]
    | succ m ihm=>
      rw[words,List.nodup_append']
      refine ⟨(ih (m+1)).map (fun a b h=>List.cons.inj h |>.2),ihm.map (fun a b h=>List.cons.inj h |>.2),?_⟩
      apply List.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
      obtain ⟨b,hb,he⟩:=List.mem_map.mp hy
      have hf:=List.cons.inj he |>.1
      omega
theorem candidate_nonneg (n m:Int) (q:List Int×Int) (h:Candidate n m q):0 ≤ n ∧ 0 ≤ m:=by
  have hl:=h.2.1.length_eq
  rw[map_constant,map_constant,List.length_append,List.length_replicate,List.length_replicate] at hl
  have he:=h.1.1.1
  change (q.1.length:Int)=n+m at he
  omega

noncomputable def candidateEnum (n m:Int):List (List Int×Int):=
  ((words n.toNat m.toNat).map (fun a=>(a,peak a))).filter (fun q=>decide (Candidate n m q))
theorem candidateEnum_ok (n m:Int) (q:List Int×Int):Candidate n m q↔q∈candidateEnum n m:=by
  rw[candidateEnum,List.mem_filter]
  simp only[decide_eq_true_eq]
  constructor
  · intro h
    have hp:=h.2.1
    rw[map_constant,map_constant] at hp
    refine ⟨List.mem_map.mpr ⟨q.1,(words_mem _ _ _).mpr hp,?_⟩,h⟩
    exact Prod.ext rfl ((maximum_iff q.1 q.2).mp h.2.2).symm
  · exact fun h=>h.2
noncomputable instance candidateFinite (n m:Int):SumLib.Finite (Candidate n m):=
  ⟨candidateEnum n m,candidateEnum_ok n m,
    ((words_nodup n.toNat m.toNat).map (fun _ _ h=>congrArg Prod.fst h)).filter _⟩
noncomputable instance zeroFinite (n m:Int):SumLib.Finite (fun q=>Candidate n m q ∧ q.2=0):=
  ⟨(candidateEnum n m).filter (fun q=>decide (q.2=0)),by
    intro q;rw[List.mem_filter];simp only[decide_eq_true_eq,←candidateEnum_ok],
    (SumLib.enum_nodup (P:=Candidate n m)).filter _⟩
noncomputable def Spec (n m out:Int):Prop:=out=SumLib.sum (Candidate n m) Prod.snd % 998244853
def P080Factorial (n:Int):Int:=(n.toNat.factorial:Int)
def P080Factorials (fl:List Int) (hi:Int):Prop:=∀j,0 ≤ j ∧ j<hi → Znth j fl 0=P080Factorial j%998244853
def P080InverseFactorials (il:List Int) (lo hi:Int):Prop:=∀j,lo ≤ j ∧ j<hi → Znth (j-lo) il 0=(P080Factorial j)^998244851%998244853
noncomputable def P080ZeroCount (n m:Int):Int:=SumLib.sum (fun q=>Candidate n m q ∧ q.2=0) (fun _=>1)%998244853
noncomputable def P080Tables (n m x y:Int) (kl dl:List Int):Prop:=
  ∀r c,0 ≤ r ∧ r ≤ n → 0 ≤ c ∧ c ≤ m → 
    ((r<x ∨ r=x ∧ c<y) → Znth (r*(m+1)+c) kl 0=P080ZeroCount r c ∧ Spec r c (Znth (r*(m+1)+c) dl 0)) ∧
    ((x<r ∨ r=x ∧ y ≤ c) → Znth (r*(m+1)+c) kl 0=0 ∧ Znth (r*(m+1)+c) dl 0=0)


theorem word_signs (n m:Nat) (a:List Int) (ha:a∈words n m):List.Forall IsSign a:=by
  apply List.forall_iff_forall_mem.mpr
  intro v hv
  have hp:=(words_mem n m a).mp ha
  rcases List.mem_append.mp (hp.subset hv) with h|h
  · have he:=List.eq_of_mem_replicate h
    subst v;exact ⟨⟨by omega,by omega⟩,Or.inr rfl⟩
  · have he:=List.eq_of_mem_replicate h
    subst v;exact ⟨⟨by omega,by omega⟩,Or.inl rfl⟩
theorem peak_upper (a:List Int) (ha:List.Forall IsSign a):peak a ≤ (a.count 1:Int):=by
  induction a with
  | nil=>simp only[peak,List.count_nil,Nat.cast_zero];omega
  | cons h t ih=>
    have hall:=List.forall_iff_forall_mem.mp ha
    have hh:=hall h List.mem_cons_self
    have ht:=ih (List.forall_iff_forall_mem.mpr (fun x hx=>hall x (List.mem_cons_of_mem h hx)))
    rcases hh.2 with rfl|rfl
    · simp only[peak,List.count_cons,show ((-1:Int)==1)=false from rfl,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_zero,Int.add_zero]
      exact max_le (by omega) (by omega)
    · simp only[peak,List.count_cons,show ((1:Int)==1)=true from rfl,ite_true,Nat.cast_add,Nat.cast_one]
      exact max_le (by omega) (by omega)
theorem pair_candidate (n m:Nat) (a:List Int) (ha:a∈words n m):Candidate n m (a,peak a):=by
  have hp:=(words_mem n m a).mp ha
  have hl:=hp.length_eq
  simp only[List.length_append,List.length_replicate] at hl
  have hs:=word_signs n m a ha
  have hc: a.count 1=n:=by
    have he:=hp.count_eq (1:Int)
    simpa only[List.count_append,List.count_replicate,show ((1:Int)==1)=true from rfl,
      show ((-1:Int)==1)=false from rfl,if_true,if_false,Nat.add_zero] using he
  have hb:=peak_upper a hs
  rw[hc] at hb
  refine ⟨⟨⟨?_,hs⟩,⟨peak_nonneg a,by omega⟩⟩,?_,peak_spec a⟩
  · change (a.length:Int)=(n:Int)+(m:Int);omega
  · change a.Perm (Zmap_range (fun _=>1) n++Zmap_range (fun _=> -1) m)
    rw[map_constant,map_constant,Int.toNat_natCast,Int.toNat_natCast]
    exact hp
theorem candidateEnum_nat (n m:Nat):candidateEnum n m=(words n m).map (fun a=>(a,peak a)):=by
  unfold candidateEnum
  simp only[Int.toNat_natCast]
  apply List.filter_eq_self.mpr
  intro q hq
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hq
  exact decide_eq_true (pair_candidate n m a ha)

def rawSum (n m:Nat):Int:=((words n m).map peak).sum
def rawCount (n m:Nat):Int:=((words n m).length:Int)
def rawZero (n m:Nat):Int:=((words n m).map (fun a=>if peak a=0 then 1 else 0)).sum
theorem fold_map_sum {A B:Type} (a:List A) (f:A → B) (g:B → Int):
  (a.map f).foldr (fun x acc=>g x+acc) 0=(a.map (fun x=>g (f x))).sum:=by
  induction a with
  | nil=>rfl
  | cons h t ih=>simp only[List.map_cons,List.foldr_cons,List.sum_cons,ih]
theorem filter_fold_count {A:Type} (a:List A) (P:A → Prop) [DecidablePred P]:
  (a.filter (fun x=>decide (P x))).foldr (fun _ (acc:Int)=>1+acc) 0=
  (a.map (fun x=>if P x then (1:Int) else 0)).sum:=by
  induction a with
  | nil=>rfl
  | cons h t ih=>
    by_cases hh:P h
    · simp only[List.filter_cons,decide_eq_true hh,ite_true,if_pos hh,List.foldr_cons,List.map_cons,List.sum_cons,ih]
    · simp only[List.filter_cons,decide_eq_false hh,Bool.false_eq_true,ite_false,if_neg hh,List.map_cons,List.sum_cons,Int.zero_add,ih]
theorem spec_raw (n m:Nat) (out:Int):Spec n m out↔out=rawSum n m%998244853:=by
  unfold Spec SumLib.sum
  change out=(candidateEnum n m).foldr (fun q acc=>q.2+acc) 0%998244853↔_
  rw[candidateEnum_nat,fold_map_sum]
  rfl
theorem zero_raw (n m:Nat):P080ZeroCount n m=rawZero n m%998244853:=by
  unfold P080ZeroCount SumLib.sum
  change ((candidateEnum n m).filter (fun q=>decide (q.2=0))).foldr (fun _ acc=>1+acc) 0%998244853=_
  rw[candidateEnum_nat,filter_fold_count,List.map_map]
  rfl
theorem peak_plus (a:List Int):peak (1::a)=peak a+1:=by
  have h:=peak_nonneg a
  rw[peak,max_eq_right (by omega:0 ≤ 1+peak a)];omega
theorem peak_minus (a:List Int):peak ((-1)::a)=peak a-1+(if peak a=0 then 1 else 0):=by
  have h:=peak_nonneg a
  by_cases he:peak a=0
  · simp only[peak,he,Int.add_zero,show max (0:Int) (-1)=0 from rfl,ite_true];omega
  · rw[peak,max_eq_right (by omega:0 ≤  -1+peak a),if_neg he];omega
theorem sum_plus_one {A:Type} (a:List A) (f:A → Int):
  (a.map (fun x=>f x+1)).sum=(a.map f).sum+(a.length:Int):=by
  induction a with
  | nil=>rfl
  | cons h t ih=>simp only[List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih];ring
theorem sum_minus_one {A:Type} (a:List A) (f:A → Int) (g:A → Int):
  (a.map (fun x=>f x-1+g x)).sum=(a.map f).sum-(a.length:Int)+(a.map g).sum:=by
  induction a with
  | nil=>rfl
  | cons h t ih=>simp only[List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih];ring
theorem raw_sum_step (n m:Nat):
  rawSum (n+1) (m+1)=rawSum n (m+1)+rawSum (n+1) m+rawCount n (m+1)-rawCount (n+1) m+rawZero (n+1) m:=by
  unfold rawSum rawCount rawZero
  rw[words,List.map_append,List.sum_append]
  simp only[List.map_map,Function.comp_def,peak_plus,peak_minus]
  rw[sum_plus_one,sum_minus_one]
  ring
theorem raw_count_step (n m:Nat):rawCount (n+1) (m+1)=rawCount n (m+1)+rawCount (n+1) m:=by
  unfold rawCount;rw[words,List.length_append,List.length_map,List.length_map,Nat.cast_add]

theorem peak_append (a b:List Int):peak (a++b)=max (peak a) (a.sum+peak b):=by
  induction a with
  | nil=>simp only[List.nil_append,peak,List.sum_nil,Int.zero_add,max_eq_right (peak_nonneg b)]
  | cons h t ih=>
    simp only[List.cons_append,peak,List.sum_cons,ih]
    omega
theorem peak_ge_sum (a:List Int):a.sum ≤ peak a:=by
  have h:=(peak_prefix a).2 a.length (by omega)
  simpa only[List.take_length] using h
theorem peak_snoc_zero (a:List Int) (h:Int):peak (a++[h])=0↔peak a=0 ∧ a.sum+h ≤ 0:=by
  rw[peak_append]
  have hp:=peak_nonneg a
  have ht:=peak_ge_sum a
  simp only[peak,Int.add_zero]
  omega
theorem word_sum (n m:Nat) (a:List Int) (ha:a∈words n m):a.sum=(n:Int)-(m:Int):=by
  have hp:=(words_mem n m a).mp ha
  have he:=hp.sum_eq
  simpa only[List.sum_append,List.sum_replicate,nsmul_eq_mul,Int.mul_one,Int.mul_neg,sub_eq_add_neg] using he
theorem zero_impossible (n m:Nat) (h:m<n):rawZero n m=0:=by
  unfold rawZero
  have he:((words n m).map (fun a=>if peak a=0 then (1:Int) else 0))=(words n m).map (fun _=>0):=by
    apply List.map_congr_left
    intro a ha
    have hs:=word_sum n m a ha
    have hb:=peak_ge_sum a
    exact if_neg (by omega)
  rw[he];simp only[List.map_const',List.sum_replicate,nsmul_zero]



theorem words_reverse (n m:Nat):((words n m).map List.reverse).Perm (words n m):=by
  apply (List.perm_ext_iff_of_nodup ((words_nodup n m).map List.reverse_injective) (words_nodup n m)).mpr
  intro a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    apply (words_mem n m _).mpr
    exact (List.reverse_perm b).trans ((words_mem n m b).mp hb)
  · intro ha
    refine List.mem_map.mpr ⟨a.reverse,?_,List.reverse_reverse a⟩
    exact (words_mem n m _).mpr ((List.reverse_perm a).trans ((words_mem n m a).mp ha))
theorem words_snoc (n m:Nat):(words (n+1) (m+1)).Perm
    ((words n (m+1)).map (fun a=>a++[1])++(words (n+1) m).map (fun a=>a++[-1])):=by
  have hr:=(words_reverse (n+1) (m+1)).symm
  have hd:(words (n+1) (m+1)).map List.reverse=
      ((words n (m+1)).map List.reverse).map (fun a=>a++[1])++
      ((words (n+1) m).map List.reverse).map (fun a=>a++[-1]) := by
    rw[words,List.map_append]
    simp only[List.map_map,Function.comp_def,List.reverse_cons]
  rw[hd] at hr
  exact hr.trans (((words_reverse n (m+1)).map _).append ((words_reverse (n+1) m).map _))

theorem raw_zero_step (n m:Nat) (hn:n ≤ m):rawZero (n+1) (m+1)=rawZero n (m+1)+rawZero (n+1) m:=by
  unfold rawZero
  have he:=((words_snoc n m).map (fun a=>if peak a=0 then (1:Int) else 0)).sum_eq
  rw[List.map_append,List.sum_append] at he
  rw[he]
  congr 1
  · congr 1
    rw[List.map_map]
    apply List.map_congr_left
    intro a ha
    have hs:=word_sum n (m+1) a ha
    have hiff:peak (a++[1])=0↔peak a=0:=by rw[peak_snoc_zero];omega
    simp only[Function.comp_def,hiff]
  · congr 1
    rw[List.map_map]
    apply List.map_congr_left
    intro a ha
    have hs:=word_sum (n+1) m a ha
    have hiff:peak (a++[-1])=0↔peak a=0:=by rw[peak_snoc_zero];omega
    simp only[Function.comp_def,hiff]
theorem peak_repeat_minus (n:Nat):peak (List.replicate n (-1))=0:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw[List.replicate_succ,peak,ih];decide
theorem peak_repeat_plus (n:Nat):peak (List.replicate n 1)=(n:Int):=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw[List.replicate_succ,peak_plus,ih];rfl
theorem raw_axes (n:Nat):rawSum 0 n=0 ∧ rawZero 0 n=1 ∧ rawSum n 0=(n:Int) ∧ (0<n →  rawZero n 0=0):=by
  have hword:words n 0=[List.replicate n 1]:=by cases n <;> simp only[words,List.replicate_zero]
  constructor
  · simp only[rawSum,words,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,peak_repeat_minus,Int.add_zero]
  constructor
  · simp only[rawZero,words,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,peak_repeat_minus,ite_true,Int.add_zero]
  constructor
  · simp only[rawSum,hword,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,peak_repeat_plus,Int.add_zero]
  · intro hn;exact zero_impossible n 0 hn
theorem words_length (n m:Nat):(words n m).length=(n+m).choose n:=by
  induction n generalizing m with
  | zero=>simp only[words,List.length_cons,List.length_nil,Nat.zero_add,Nat.choose_zero_right]
  | succ n ih=>
    induction m with
    | zero=>simp only[words,List.length_cons,List.length_nil,Nat.add_zero,Nat.choose_self]
    | succ m ihm=>
      rw[words,List.length_append,List.length_map,List.length_map,ih,ihm]
      have he:(n+1+(m+1))=(n+m+1)+1:=by omega
      rw[he,Nat.choose_succ_succ]
      congr 1 <;> congr 1 <;> omega
theorem count_factorials (n m:Nat):rawCount n m*(n.factorial:Int)*(m.factorial:Int)=((n+m).factorial:Int):=by
  unfold rawCount
  rw[words_length]
  have h:=Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n m)
  rw[Nat.add_sub_cancel_left] at h
  exact_mod_cast h
theorem zero_range (n m:Int):0 ≤ P080ZeroCount n m ∧ P080ZeroCount n m<998244853:=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
theorem spec_range (n m out:Int) (h:Spec n m out):0 ≤ out ∧ out<998244853:=by
  rw[h];exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
theorem zero_recurrence (n m:Int) (hn:0<n) (hm:0<m):
  P080ZeroCount n m=if n ≤ m then (P080ZeroCount (n-1) m+P080ZeroCount n (m-1))%998244853 else 0:=by
  let x:Nat:=(n-1).toNat
  let y:Nat:=(m-1).toNat
  have hx:n=(x+1:Nat):=by dsimp[x];omega
  have hy:m=(y+1:Nat):=by dsimp[y];omega
  rw[hx,hy]
  have hnx:((x+1:Nat):Int)-1=(x:Int):=by omega
  have hmy:((y+1:Nat):Int)-1=(y:Int):=by omega
  rw[hnx,hmy,zero_raw,zero_raw,zero_raw]
  split_ifs with h
  · rw[raw_zero_step x y (by omega),Int.add_emod]
  · rw[zero_impossible (x+1) (y+1) (by omega)];rfl
theorem boundaries (n:Int) (hn:0 ≤ n ∧ n ≤ 2000):
    Spec 0 n 0 ∧ P080ZeroCount 0 n=1 ∧ Spec n 0 n ∧ (0<n → P080ZeroCount n 0=0):=by
  have he:n=(n.toNat:Int):=by omega
  rw[he]
  have h:=raw_axes n.toNat
  have h0:((0:Nat):Int)=0:=rfl
  rw[←h0,spec_raw,zero_raw,spec_raw,zero_raw]
  refine ⟨by rw[h.1];rfl,by rw[h.2.1];rfl,?_,?_⟩
  · rw[h.2.2.1];symm;exact Int.emod_eq_of_lt (by omega) (by omega)
  · intro hp;rw[h.2.2.2 (by omega)];rfl



theorem modulus_prime:Nat.Prime 998244853:=by norm_num
theorem factorial_succ (n:Int) (hn:0 ≤ n):P080Factorial (n+1)=P080Factorial n*(n+1):=by
  unfold P080Factorial
  have he:(n+1).toNat=n.toNat+1:=by omega
  rw[he,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg hn]
  ring
local instance:Fact (Nat.Prime 998244853):=⟨modulus_prime⟩
abbrev F:=ZMod 998244853
theorem fermat_nonzero (a:Int) (ha:(a:F)≠0):a^998244852%998244853=1:=by
  have hu:=pow_card_eq_one (x:=Units.mk0 (a:F) ha)
  have hcard:Fintype.card Fˣ=998244852:=by rw[Fintype.card_units,ZMod.card]
  rw[hcard] at hu
  have hp:(a:F)^998244852=1:=by
    simpa only[Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one] using congrArg Units.val hu
  have he:((a^998244852:Int):F)=((1:Int):F):=by simpa only[Int.cast_pow,Int.cast_one] using hp
  exact (ZMod.intCast_eq_intCast_iff' _ _ 998244853).mp he
theorem factorial_inverse (k:Nat) (hk:k ≤ 4000):
    ((k.factorial:Int)*(k.factorial:Int)^998244851)%998244853=1:=by
  have hz:((k.factorial:Int):F)≠0:=by
    intro hz
    have hd:998244853 ∣ k.factorial:=(ZMod.natCast_eq_zero_iff k.factorial 998244853).mp (by simpa only[Int.cast_natCast] using hz)
    have hle:=modulus_prime.dvd_factorial.mp hd
    omega
  have h:=fermat_nonzero (k.factorial:Int) hz
  rw[←pow_succ']
  exact h
theorem small_fermat (i:Int) (hi:1 ≤ i ∧ i ≤ 4000):i^998244852%998244853=1:=by
  apply fermat_nonzero
  intro hz
  have he:i%998244853=0%998244853:=(ZMod.intCast_eq_intCast_iff' _ _ 998244853).mp (by simpa only[Int.cast_zero] using hz)
  rw[Int.emod_eq_of_lt (by omega) (by omega)] at he
  omega
theorem inverse_down (i:Int) (hi:1 ≤ i ∧ i ≤ 4000):
  ((P080Factorial i)^998244851%998244853*i)%998244853=(P080Factorial (i-1))^998244851%998244853:=by
  have hf:P080Factorial i=P080Factorial (i-1)*i:=by
    simpa only[Int.sub_add_cancel] using factorial_succ (i-1) (by omega)
  rw[Int.mul_emod,Int.emod_emod,←Int.mul_emod,hf,mul_pow]
  have he:(P080Factorial (i-1))^998244851*i^998244851*i=(P080Factorial (i-1))^998244851*i^998244852:=by
    rw[mul_assoc,←pow_succ]
  rw[he,Int.mul_emod,small_fermat i hi,Int.mul_one,Int.emod_emod]
theorem binomial_mod (n m:Nat) (h:n+m ≤ 4000):
  (((n+m).factorial:Int)*(n.factorial:Int)^998244851*(m.factorial:Int)^998244851)%998244853=rawCount n m%998244853:=by
  rw[←count_factorials]
  have he:rawCount n m*(n.factorial:Int)*(m.factorial:Int)*(n.factorial:Int)^998244851*(m.factorial:Int)^998244851=
    rawCount n m*((n.factorial:Int)*(n.factorial:Int)^998244851)*((m.factorial:Int)*(m.factorial:Int)^998244851):=by ring
  rw[he,Int.mul_emod (rawCount n m*((n.factorial:Int)*(n.factorial:Int)^998244851)) ((m.factorial:Int)*(m.factorial:Int)^998244851),Int.mul_emod (rawCount n m) ((n.factorial:Int)*(n.factorial:Int)^998244851),factorial_inverse n (by omega),factorial_inverse m (by omega)]
  simp only[Int.mul_one,Int.emod_emod]
theorem sum_recurrence (n m A B:Int) (hn:0<n) (hm:0<m) (hbound:n+m ≤ 4000)
    (ha:Spec (n-1) m A) (hb:Spec n (m-1) B):
  Spec n m ((P080Factorial (n+m-1)*(P080Factorial (n-1))^998244851*(P080Factorial m)^998244851+
    A+B-P080Factorial (n+m-1)*(P080Factorial n)^998244851*(P080Factorial (m-1))^998244851+
    P080ZeroCount n (m-1))%998244853):=by
  let x:Nat:=(n-1).toNat
  let y:Nat:=(m-1).toNat
  have hx:n=(x+1:Nat):=by dsimp[x];omega
  have hy:m=(y+1:Nat):=by dsimp[y];omega
  have hnx:n-1=(x:Int):=by omega
  have hmy:m-1=(y:Int):=by omega
  rw[hnx,hy,spec_raw] at ha
  rw[hx,hmy,spec_raw] at hb
  rw[hx,hy,spec_raw,raw_sum_step]
  have hxx:((x+1:Nat):Int)-1=(x:Int):=by omega
  have hyy:((y+1:Nat):Int)-1=(y:Int):=by omega
  have htot:((x+1:Nat):Int)+((y+1:Nat):Int)-1=((x+(y+1):Nat):Int):=by omega
  have htot2:x+(y+1)=x+1+y:=by omega
  rw[hxx,hyy,zero_raw,ha,hb]
  simp only[P080Factorial,htot,Int.toNat_natCast]
  have hca:=binomial_mod x (y+1) (by omega)
  have hcb:=binomial_mod (x+1) y (by omega)
  rw[←htot2] at hcb
  simp only[Int.add_emod,Int.sub_emod,Int.emod_emod,hca,hcb]
  have hswap:(rawCount x (y+1)+rawSum x (y+1)+rawSum (x+1) y)%998244853=
    (rawSum x (y+1)+rawSum (x+1) y+rawCount x (y+1))%998244853:=by
      exact congrArg (fun z:Int=>z%998244853) (by ac_rfl)
  simp only[Int.add_emod,Int.emod_emod] at hswap
  rw[hswap]
theorem mod_bounds (a:Int):0 ≤ a%998244853 ∧ a%998244853<998244853:=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
theorem rem_eq_mod (a:Int) (ha:0 ≤ a):Z.rem a 998244853=a%998244853:=Int.tmod_eq_emod_of_nonneg ha
theorem rem_bounds (a:Int) (ha:0 ≤ a):0 ≤ Z.rem a 998244853 ∧ Z.rem a 998244853<998244853:=by
  rw[rem_eq_mod a ha];exact mod_bounds a
theorem rem_normalize (a:Int):Z.rem (Z.rem a 998244853+998244853) 998244853=a%998244853:=by
  change (a.tmod 998244853+998244853).tmod 998244853=a%998244853
  have he:=Int.emod_eq_tmod (a:=a) (b:=998244853)
  by_cases h:0 ≤ a ∨ (998244853:Int)∣a
  · simp only[if_pos h,Nat.cast_zero,Int.add_zero] at he
    rw[←he,Int.tmod_eq_emod_of_nonneg (by have hb:=mod_bounds a;omega)]
    simp only[Int.add_emod,Int.emod_self,Int.add_zero,Int.emod_emod]
  · simp only[if_neg h] at he
    change a%998244853=a.tmod 998244853+998244853 at he
    rw[←he,Int.tmod_eq_emod_of_nonneg (mod_bounds a).1,Int.emod_emod]

theorem rem_triple (a b c:Int) (ha:0 ≤ a) (hb:0 ≤ b) (hc:0 ≤ c):
  Z.rem (Z.rem (a*b) 998244853*c) 998244853=(a*b*c)%998244853:=by
  have hprod:0 ≤ a*b:=Int.mul_nonneg ha hb
  have hrem:0 ≤ Z.rem (a*b) 998244853:=(rem_bounds _ hprod).1
  rw[rem_eq_mod _ (Int.mul_nonneg hrem hc),rem_eq_mod _ hprod]
  simp only[Int.mul_emod,Int.emod_emod]
theorem cell_value (N n m:Int) (fl il:List Int) (A B K:Int)
    (hn:0<n) (hm:0<m) (hN:n+m ≤ N) (hb:N ≤ 4000)
    (hf:P080Factorials fl (N+1)) (hi:P080InverseFactorials il 0 (N+1))
    (ha:Spec (n-1) m A) (hc:Spec n (m-1) B) (hk:K=P080ZeroCount n (m-1)):
  Spec n m (Z.rem (Z.rem
    (Z.rem (Z.rem (Znth (n+m-1) fl 0*Znth m il 0) 998244853*Znth (n-1) il 0) 998244853+A+B-
     Z.rem (Z.rem (Znth (n+m-1) fl 0*Znth n il 0) 998244853*Znth (m-1) il 0) 998244853+K)
    998244853+998244853) 998244853):=by
  have hfl:∀j,0 ≤ j ∧ j<N+1 → Znth j fl 0=P080Factorial j%998244853:=hf
  have hil:∀j,0 ≤ j ∧ j<N+1 → Znth j il 0=(P080Factorial j)^998244851%998244853:=by
    intro j hj;simpa only[Int.sub_zero] using hi j hj
  have hfn:0 ≤ Znth (n+m-1) fl 0:=by rw[hfl _ (by omega)];exact (mod_bounds _).1
  have hin:∀j,0 ≤ j ∧ j<N+1 → 0 ≤ Znth j il 0:=by intro j hj;rw[hil j hj];exact (mod_bounds _).1
  rw[rem_normalize,rem_triple _ _ _ hfn (hin _ (by omega)) (hin _ (by omega)),rem_triple _ _ _ hfn (hin _ (by omega)) (hin _ (by omega))]
  rw[hfl _ (by omega),hil _ (by omega),hil _ (by omega),hil _ (by omega),hil _ (by omega),hk]
  have hs:=sum_recurrence n m A B hn hm (by omega) ha hc
  unfold Spec at hs ⊢
  rw[←hs]
  generalize h1:(P080Factorial m)^998244851=im
  generalize h2:(P080Factorial (n-1))^998244851=in1
  generalize h3:(P080Factorial n)^998244851=inn
  generalize h4:(P080Factorial (m-1))^998244851=im1
  generalize h5:P080Factorial (n+m-1)=ff
  have hm (a:Int):Int.ModEq 998244853 (a%998244853) a:=Int.emod_emod a 998244853
  have hleft:=((hm ff).mul (hm im)).mul (hm in1)
  have hright:=((hm ff).mul (hm inn)).mul (hm im1)
  change (ff%998244853*(im%998244853)*(in1%998244853))%998244853=(ff*im*in1)%998244853 at hleft
  change (ff%998244853*(inn%998244853)*(im1%998244853))%998244853=(ff*inn*im1)%998244853 at hright
  rw[hleft,hright,show ff*im*in1=ff*in1*im by ring]
  simp only[Int.add_emod,Int.sub_emod,Int.emod_emod]




theorem flat_bounds (n m r c:Int) (hn:0 ≤ n) (hm:0 ≤ m) (hr:0 ≤ r ∧ r ≤ n) (hc:0 ≤ c ∧ c ≤ m):
    0 ≤ r*(m+1)+c ∧ r*(m+1)+c<(n+1)*(m+1):=by
  have hl:=Int.mul_nonneg hr.1 (by omega:0 ≤ m+1)
  have hu:=Int.mul_le_mul_of_nonneg_right hr.2 (by omega:0 ≤ m+1)
  constructor <;> nlinarith only[hl,hu,hc.1,hc.2,hm]
theorem flat_lt (m r c x y:Int) (hm:0 ≤ m) (hr:r<x) (hc:c ≤ m) (hy:0 ≤ y):r*(m+1)+c<x*(m+1)+y:=by
  have hmul:=Int.mul_le_mul_of_nonneg_right (show r+1 ≤ x by omega) (by omega:0 ≤ m+1)
  nlinarith only[hm,hc,hy,hmul]
theorem flat_inj (m r c x y:Int) (hm:0 ≤ m) (hc:0 ≤ c ∧ c ≤ m) (hy:0 ≤ y ∧ y ≤ m)
    (he:r*(m+1)+c=x*(m+1)+y):r=x ∧ c=y:=by
  have hr:r=x:=by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hlt:=flat_lt m r c x y hm h hc.2 hy.1;omega
    · have hlt:=flat_lt m x y r c hm h hy.2 hc.1;omega
  subst r
  exact ⟨rfl,by omega⟩
theorem tables_step (n m x y:Int) (kl dl:List Int) (kv dv:Int)
    (hn:0 ≤ n) (hm:0 ≤ m) (hx:0 ≤ x ∧ x ≤ n) (hy:0 ≤ y ∧ y ≤ m)
    (hkl:Zlength kl=(n+1)*(m+1)) (hdl:Zlength dl=(n+1)*(m+1))
    (ht:P080Tables n m x y kl dl) (hk:kv=P080ZeroCount x y) (hd:Spec x y dv):
    P080Tables n m x (y+1) (replace_Znth (x*(m+1)+y) kv kl) (replace_Znth (x*(m+1)+y) dv dl):=by
  intro r c hr hc
  have hi:=flat_bounds n m x y hn hm hx hy
  have hj:=flat_bounds n m r c hn hm hr hc
  by_cases he:r=x ∧ c=y
  · rcases he with ⟨rfl,rfl⟩
    rw[Znth_replace_Znth_Same 0 kl _ kv (by omega),Znth_replace_Znth_Same 0 dl _ dv (by omega)]
    exact ⟨fun _=>⟨hk,hd⟩,fun h=>by omega⟩
  · have hne:x*(m+1)+y≠r*(m+1)+c:=by
      intro heq;exact he (flat_inj m r c x y hm hc hy heq.symm)
    rw[Znth_replace_Znth_Diff 0 kl _ _ kv (by omega) (by omega) hne,
       Znth_replace_Znth_Diff 0 dl _ _ dv (by omega) (by omega) hne]
    have ho:=ht r c hr hc
    exact ⟨fun h=>ho.1 (by omega),fun h=>ho.2 (by omega)⟩
theorem tables_step_D (n m x y:Int) (kl dl:List Int) (dv:Int)
    (hn:0 ≤ n) (hm:0 ≤ m) (hx:0 ≤ x ∧ x ≤ n) (hy:0 ≤ y ∧ y ≤ m)
    (hkl:Zlength kl=(n+1)*(m+1)) (hdl:Zlength dl=(n+1)*(m+1))
    (ht:P080Tables n m x y kl dl) (hk:Znth (x*(m+1)+y) kl 0=P080ZeroCount x y) (hd:Spec x y dv):
    P080Tables n m x (y+1) kl (replace_Znth (x*(m+1)+y) dv dl):=by
  have h:=tables_step n m x y kl dl (Znth (x*(m+1)+y) kl 0) dv hn hm hx hy hkl hdl ht hk hd
  rw[replace_Znth_Znth] at h;exact h
theorem tables_start (n m:Int) (kl dl:List Int) (hn:0 ≤ n) (hm:0 ≤ m ∧ m ≤ 2000)
    (hk0:∀j,0 ≤ j ∧ j<m+1 → Znth j kl 0=1)
    (hk1:∀j,m+1 ≤ j ∧ j<(n+1)*(m+1) → Znth j kl 0=0)
    (hd:∀j,0 ≤ j ∧ j<(n+1)*(m+1) → Znth j dl 0=0):P080Tables n m 1 0 kl dl:=by
  intro r c hr hc
  have hb:=flat_bounds n m r c hn hm.1 hr hc
  constructor
  · intro h
    have he:r=0:=by omega
    subst r
    simp only[Int.zero_mul,Int.zero_add]
    have hax:=boundaries c (by omega)
    refine ⟨?_,?_⟩
    · rw[hk0 c (by omega),hax.2.1]
    · have he:=hd c (by simpa only[Int.zero_mul,Int.zero_add] using hb)
      rw[he];exact hax.1
  · intro h
    have hmul:=Int.mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) (by omega:0 ≤ m+1)
    exact ⟨hk1 _ ⟨by nlinarith only[hmul,hc.1],hb.2⟩,hd _ hb⟩
theorem tables_new_row (n m x:Int) (kl dl:List Int) (ht:P080Tables n m x (m+1) kl dl):
    P080Tables n m (x+1) 0 kl dl:=by
  intro r c hr hc
  have h:=ht r c hr hc
  exact ⟨fun he=>h.1 (by omega),fun he=>h.2 (by omega)⟩
theorem tables_exit (n m:Int) (kl dl:List Int) (hn:0 ≤ n) (hm:0 ≤ m) (ht:P080Tables n m (n+1) 0 kl dl):
    Spec n m (Znth (n*(m+1)+m) dl 0):=(ht n m ⟨hn,by omega⟩ ⟨hm,by omega⟩).1 (by omega) |>.2
theorem tables_row_entry (n m x:Int) (kl dl:List Int)
    (hn:0 ≤ n ∧ n ≤ 2000) (hm:0 ≤ m) (hx:1 ≤ x ∧ x ≤ n)
    (hkl:Zlength kl=(n+1)*(m+1)) (hdl:Zlength dl=(n+1)*(m+1)) (ht:P080Tables n m x 0 kl dl):
    P080Tables n m x 1 kl (replace_Znth (x*(m+1)) x dl):=by
  have hb:=boundaries x (by omega)
  have hz:Znth (x*(m+1)+0) kl 0=P080ZeroCount x 0:=by
    rw[(ht x 0 (by omega) (by omega)).2 (by omega) |>.1,hb.2.2.2 (by omega)]
  simpa only[Int.add_zero] using tables_step_D n m x 0 kl dl x hn.1 hm (by omega) (by omega) hkl hdl ht hz hb.2.2.1
theorem updated_bounds (a:List Int) (i v:Int) (hi:0 ≤ i ∧ i<Zlength a)
    (hv:0 ≤ v ∧ v<998244853)
    (ha:∀j,0 ≤ j ∧ j<Zlength a → 0 ≤ Znth j a 0 ∧ Znth j a 0<998244853):
    ∀j,0 ≤ j ∧ j<Zlength a → 0 ≤ Znth j (replace_Znth i v a) 0 ∧ Znth j (replace_Znth i v a) 0<998244853:=by
  intro j hj
  by_cases he:j=i
  · subst j;rw[Znth_replace_Znth_Same 0 a i v hi];exact hv
  · rw[Znth_replace_Znth_Diff 0 a i j v hi hj (Ne.symm he)];exact ha j hj
theorem array_pair_bounds (kl dl:List Int) (len i kv dv:Int)
    (hkl:Zlength kl=len) (hdl:Zlength dl=len) (hi:0 ≤ i ∧ i<len)
    (hk:0 ≤ kv ∧ kv<998244853) (hd:0 ≤ dv ∧ dv<998244853)
    (h:∀j,0 ≤ j ∧ j<len → ((0 ≤ Znth j kl 0 ∧ Znth j kl 0<998244853) ∧ 0 ≤ Znth j dl 0) ∧ Znth j dl 0<998244853):
    ∀j,0 ≤ j ∧ j<len → ((0 ≤ Znth j (replace_Znth i kv kl) 0 ∧ Znth j (replace_Znth i kv kl) 0<998244853) ∧ 0 ≤ Znth j (replace_Znth i dv dl) 0) ∧ Znth j (replace_Znth i dv dl) 0<998244853:=by
  have hk':=updated_bounds kl i kv (by omega) hk (fun j hj=>(h j (by omega)).1.1)
  have hd':=updated_bounds dl i dv (by omega) hd (fun j hj=>⟨(h j (by omega)).1.2,(h j (by omega)).2⟩)
  intro j hj
  exact ⟨⟨hk' j (by omega),(hd' j (by omega)).1⟩,(hd' j (by omega)).2⟩



theorem pow_as_nat (a e:Int) (he:0 ≤ e):Z.pow a e=a^e.toNat:=by
  cases e with
  | ofNat n=>rfl
  | negSucc n=>omega
theorem pow_nonnegative (a e:Int) (ha:0 ≤ a) (he:0 ≤ e):0 ≤ Z.pow a e:=by
  rw[pow_as_nat a e he];exact pow_nonneg ha _
theorem pow_mod (a:Int) (e:Nat):((a%998244853)^e)%998244853=a^e%998244853:=by
  have h:Int.ModEq 998244853 (a%998244853) a:=Int.emod_emod a 998244853
  exact h.pow e
theorem pow_even (a q:Int) (hq:0 ≤ q):Z.pow a (2*q)=Z.pow (a*a) q:=by
  rw[pow_as_nat a (2*q) (by omega),pow_as_nat (a*a) q hq]
  rw[show (2*q).toNat=2*q.toNat by omega,pow_mul,pow_two]
theorem pow_odd (a q:Int) (hq:0 ≤ q):Z.pow a (2*q+1)=a*Z.pow (a*a) q:=by
  rw[pow_as_nat a (2*q+1) (by omega),pow_as_nat (a*a) q hq]
  rw[show (2*q+1).toNat=2*q.toNat+1 by omega,pow_succ,pow_mul,pow_two,mul_comm]
theorem power_even (r a q:Int) (hr:0 ≤ r) (ha:0 ≤ a) (hq:0 ≤ q):
  Z.rem (r*Z.pow (Z.rem (a*a) 998244853) q) 998244853=Z.rem (r*Z.pow a (2*q)) 998244853:=by
  rw[rem_eq_mod (a*a) (mul_nonneg ha ha)]
  rw[rem_eq_mod _ (mul_nonneg hr (pow_nonnegative _ _ (mod_bounds _).1 hq)),
    rem_eq_mod _ (mul_nonneg hr (pow_nonnegative a _ ha (by omega))),pow_even a q hq]
  rw[pow_as_nat _ q hq,pow_as_nat _ q hq]
  exact (show Int.ModEq 998244853 r r from rfl).mul (show Int.ModEq 998244853 (((a*a)%998244853)^q.toNat) ((a*a)^q.toNat) from pow_mod _ _)
theorem power_odd (r a q:Int) (hr:0 ≤ r) (ha:0 ≤ a) (hq:0 ≤ q):
  Z.rem (Z.rem (r*a) 998244853*Z.pow (Z.rem (a*a) 998244853) q) 998244853=Z.rem (r*Z.pow a (2*q+1)) 998244853:=by
  rw[rem_eq_mod (a*a) (mul_nonneg ha ha),rem_eq_mod (r*a) (mul_nonneg hr ha)]
  rw[rem_eq_mod _ (mul_nonneg (mod_bounds _).1 (pow_nonnegative _ _ (mod_bounds _).1 hq)),
    rem_eq_mod _ (mul_nonneg hr (pow_nonnegative a _ ha (by omega))),pow_odd a q hq]
  rw[pow_as_nat _ q hq,pow_as_nat _ q hq]
  rw[Int.mul_emod,Int.emod_emod,pow_mod,←Int.mul_emod]
  congr 1;ring
theorem shift_one (x:Int):Z.shiftr x 1=x/2:=by
  change x >>> 1=x/2;rw[Int.shiftRight_eq_div_pow];rfl
theorem land_one (x:Int):Z.land x 1=x%2:=by
  have h:=Z.land_ones x 1 (by omega)
  change Z.land x 1=Int.fmod x 2 at h
  rw[Int.fmod_eq_emod_of_nonneg x (by omega)] at h;exact h
theorem shift_bounds (x:Int) (hx:0 ≤ x):0 ≤ Z.shiftr x 1 ∧ Z.shiftr x 1 ≤ x:=by rw[shift_one];omega
theorem shift_odd (x:Int) (h:Z.land x 1≠0):x=2*Z.shiftr x 1+1:=by rw[land_one] at h;rw[shift_one];omega
theorem shift_even (x:Int) (h:Z.land x 1=0):x=2*Z.shiftr x 1:=by rw[land_one] at h;rw[shift_one];omega
theorem mod_product_bounds (a b:Int) (ha:0 ≤ a ∧ a<998244853) (hb:0 ≤ b ∧ b<998244853):
    0 ≤ a*b ∧ a*b ≤ 996492785345501904:=by
  have h:=Int.mul_le_mul (show a ≤ 998244852 by omega) (show b ≤ 998244852 by omega) hb.1 (by omega:0 ≤ (998244852:Int))
  exact ⟨mul_nonneg ha.1 hb.1,by norm_num only at h;omega⟩
theorem factorial_rem (j:Int):Z.rem (P080Factorial j) 998244853=P080Factorial j%998244853:=
  rem_eq_mod _ (by unfold P080Factorial;omega)
theorem factorial_value_next (fl:List Int) (i:Int) (hi:1 ≤ i)
    (hv:Znth (i-1) fl 0=Z.rem (P080Factorial (i-1)) 998244853):
    Z.rem (Znth (i-1) fl 0*i) 998244853=Z.rem (P080Factorial i) 998244853:=by
  rw[hv,factorial_rem,factorial_rem,rem_eq_mod _ (mul_nonneg (mod_bounds _).1 (by omega))]
  have he:P080Factorial i=P080Factorial (i-1)*i:=by simpa only[Int.sub_add_cancel] using factorial_succ (i-1) (by omega)
  rw[he];simp only[Int.mul_emod,Int.emod_emod]
theorem append_length (a:List Int) (v:Int):Zlength (a++[v])=Zlength a+1:=by rw[Zlength_app,Zlength_cons,Zlength_nil];omega
theorem append_old (a:List Int) (v i:Int) (hi:0 ≤ i ∧ i<Zlength a):Znth i (a++[v]) 0=Znth i a 0:=ListLib.app_Znth1 0 a [v] i hi
theorem append_last (a:List Int) (v:Int):Znth (Zlength a) (a++[v]) 0=v:=by rw[app_Znth2 0 a [v] (Zlength a) (by omega),Int.sub_self];rfl
theorem inverse_cons (il:List Int) (i N v:Int) (hi:1 ≤ i ∧ i ≤ N) (hN:N ≤ 4000)
    (hl:Zlength il=N+1-i) (hv:v=Z.rem (Znth 0 il 0*i) 998244853) (h:P080InverseFactorials il i (N+1)):
    P080InverseFactorials (v::il) (i-1) (N+1):=by
  have he:=h i (by omega)
  rw[Int.sub_self] at he
  have hval:v=(P080Factorial (i-1))^998244851%998244853:=by
    rw[hv,he,rem_eq_mod _ (mul_nonneg (mod_bounds _).1 (by omega)),inverse_down i (by omega)]
  intro j hj
  by_cases hz:j=i-1
  · rw[hz,Int.sub_self,Znth0_cons];exact hval
  · rw[Znth_cons 0 (j-(i-1)) v il (by omega)]
    have heq:j-(i-1)-1=j-i:=by omega
    rw[heq];exact h j (by omega)



theorem rem_signed_bounds (v:Int):-998244853<Z.rem v 998244853 ∧ Z.rem v 998244853<998244853:=by
  have he:=Int.emod_eq_tmod (a:=v) (b:=998244853)
  have hb:=mod_bounds v
  change -998244853<v.tmod 998244853 ∧ v.tmod 998244853<998244853
  split_ifs at he <;> norm_num only[Nat.cast_zero,Int.add_zero] at he <;> omega
theorem signed_product_bounds (a b:Int) (ha:-998244853<a ∧ a<998244853) (hb:-998244853<b ∧ b<998244853):
    -996492786540991609 ≤ a*b ∧ a*b ≤ 996492786540991609:=by
  have hpa:|a| ≤ 998244853:=abs_le.mpr ⟨by omega,by omega⟩
  have hpb:|b| ≤ 998244853:=abs_le.mpr ⟨by omega,by omega⟩
  have hp:=mul_le_mul hpa hpb (abs_nonneg b) (by omega:0 ≤ (998244853:Int))
  rw[←abs_mul] at hp
  exact abs_le.mp hp


end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P080_1204E_natasha_sasha_and_prefix_sums_lib
