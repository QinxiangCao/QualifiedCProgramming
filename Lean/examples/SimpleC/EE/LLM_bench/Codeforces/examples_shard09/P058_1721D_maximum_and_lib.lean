import SimpleC.SL.LeanPrinterPrelude
import AUXLib.Sorting
import AUXLib.MonotonicList
import MaxMinLib.Interface
import Mathlib.Data.List.Perm.Basic
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib
open AUXLib MaxMinLib
def AndList30 (xs : List Int) : Int := xs.foldr Z.land (Z.pow 2 30-1)
def AndCandidate (a b : List Int) (v : Int) : Prop := ∃ p,p.Perm b ∧ v=AndList30 ((combine a p).map (fun q=>Z.lxor q.1 q.2))
def Pre (_a _b : List Int) : Prop := True
def Spec (a b : List Int) (out : Int) : Prop := max_value_of_subset (·≤·) (AndCandidate a b) id out
def MaskedLeft (a : List Int) (mask : Int) : List Int := a.map (fun x=>Z.land x mask)
def MaskedComplementRight (b : List Int) (mask : Int) : List Int := b.map (fun x=>Z.land (Z.lnot x) mask)
def MaskFeasible (a b : List Int) (mask : Int) : Prop := (MaskedLeft a mask).Perm (MaskedComplementRight b mask)
def MaskedBuffersPrefix (a b : List Int) (mask : Int) (ka kb : List Int) (upto : Int) : Prop := ka=MaskedLeft (sublist 0 upto a) mask ∧ kb=MaskedComplementRight (sublist 0 upto b) mask
def GreedyMaskPrefixOptimal (a b : List Int) (bit ans : Int) : Prop := MaskFeasible a b ans ∧ ans=Z.shiftl (Z.shiftr ans (bit+1)) (bit+1) ∧ ∀ v,AndCandidate a b v → Z.shiftr v (bit+1)≤Z.shiftr ans (bit+1)

theorem mask30 (x : Int) : Z.land x (Z.pow 2 30-1)=x%1073741824 := by
  have h:=Z.land_ones x 30 (by omega)
  change Z.land x (Z.pow 2 30-1)=Z.modulo x 1073741824 at h
  rw[h];exact Int.fmod_eq_emod_of_nonneg x (by omega)
theorem andlist_range (xs : List Int) : 0≤AndList30 xs ∧ AndList30 xs<Z.pow 2 30 := by
  induction xs with
  | nil => exact ⟨by decide,by decide⟩
  | cons x xs ih =>
    have ht:Z.land (AndList30 xs) (Z.pow 2 30-1)=AndList30 xs := by rw[mask30];apply Int.emod_eq_of_lt ih.1;exact ih.2
    have he:Z.land (Z.land x (AndList30 xs)) (Z.pow 2 30-1)=Z.land x (AndList30 xs) := by rw[←Z.land_assoc,ht]
    rw[mask30] at he
    change 0≤Z.land x (AndList30 xs) ∧ Z.land x (AndList30 xs)<1073741824
    omega
theorem candidate_range (a b : List Int) (v : Int) (h:AndCandidate a b v) : 0≤v ∧ v<Z.pow 2 30 := by
  obtain ⟨p,_,rfl⟩:=h;exact andlist_range _
theorem land_nested_left (x y mask : Int) (h:Z.land (Z.land x y) mask=mask) : Z.land x mask=mask := by
  apply Z.bits_inj'
  intro i hi
  have hb:=congrArg (fun z=>Z.testbit z i) h
  simp only[Z.land_spec] at hb ⊢
  cases hx:Z.testbit x i <;> cases hy:Z.testbit y i <;> cases hm:Z.testbit mask i
  all_goals simp only[hx,hy,hm,Bool.false_and,Bool.true_and,Bool.and_false,Bool.and_true,Bool.false_eq_true] at hb ⊢
  all_goals assumption
theorem land_nested_right (x y mask : Int) (h:Z.land (Z.land x y) mask=mask) : Z.land y mask=mask := by
  rw[Z.land_comm x y] at h;exact land_nested_left y x mask h
theorem lnot_bit (x n : Int) (hn:0≤n) : Z.testbit (Z.lnot x) n= !(Z.testbit x n) := by
  cases n with
  | negSucc n => omega
  | ofNat n => cases x <;> simp only[Z.testbit,Z.lnot,Bool.not_not]
theorem xor_opposites (x y mask : Int) (h:Z.land (Z.lxor x y) mask=mask) : Z.land x mask=Z.land (Z.lnot y) mask := by
  apply Z.bits_inj'
  intro i hi
  have hb:=congrArg (fun z=>Z.testbit z i) h
  simp only[Z.land_spec,Z.lxor_spec] at hb
  rw[Z.land_spec,Z.land_spec,lnot_bit y i hi]
  cases hx:Z.testbit x i <;> cases hy:Z.testbit y i <;> cases hm:Z.testbit mask i
  all_goals simp only[hx,hy,hm,Bool.xor,Bool.true_bne,Bool.false_bne,Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,Bool.and_false,Bool.and_true,Bool.false_eq_true,↓reduceIte] at hb ⊢
  all_goals assumption
theorem paired_xor (x y mask : Int) (h:Z.land x mask=Z.land (Z.lnot y) mask) : Z.land mask (Z.lxor x y)=mask := by
  apply Z.bits_inj'
  intro i hi
  have hb:=congrArg (fun z=>Z.testbit z i) h
  simp only[Z.land_spec,lnot_bit y i hi] at hb
  simp only[Z.land_spec,Z.lxor_spec]
  cases hx:Z.testbit x i <;> cases hy:Z.testbit y i <;> cases hm:Z.testbit mask i
  all_goals simp only[hx,hy,hm,Bool.xor,Bool.true_bne,Bool.false_bne,Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,Bool.and_false,Bool.and_true,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] at hb ⊢
  all_goals assumption
theorem andlist_each (xs : List Int) (mask : Int) (h:Z.land (AndList30 xs) mask=mask) : Forall (fun x=>Z.land x mask=mask) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (land_nested_left x _ mask h) (ih (land_nested_right x _ mask h))
theorem map_pairs_equal (a p : List Int) (mask : Int) (hlen:a.length=p.length)
    (h:Forall (fun q:Int×Int=>Z.land (Z.lxor q.1 q.2) mask=mask) (combine a p)) : MaskedLeft a mask=MaskedComplementRight p mask := by
  induction a generalizing p with
  | nil => cases p with
    | nil => rfl
    | cons y p => simp only[List.length_nil,List.length_cons] at hlen;omega
  | cons x a ih =>
    cases p with
    | nil => simp only[List.length_nil,List.length_cons] at hlen;omega
    | cons y p =>
      cases h with
      | cons hxy ht =>
        change Z.land x mask::MaskedLeft a mask=Z.land (Z.lnot y) mask::MaskedComplementRight p mask
        rw[xor_opposites x y mask hxy,ih p (by simp only[List.length_cons] at hlen;omega) ht]
theorem candidate_feasible (a b : List Int) (v mask : Int) (hlen:Zlength a=Zlength b) (h:AndCandidate a b v) (hm:Z.land v mask=mask) : MaskFeasible a b mask := by
  obtain ⟨p,hp,rfl⟩:=h
  have hpLen:=hp.length_eq
  have hap:a.length=p.length := by change (a.length:Int)=(b.length:Int) at hlen;omega
  have hh:=andlist_each ((combine a p).map (fun q=>Z.lxor q.1 q.2)) mask hm
  have hh':Forall (fun q:Int×Int=>Z.land (Z.lxor q.1 q.2) mask=mask) (combine a p) := by
    apply Forall.iff_forall_mem.mpr
    intro q hq;exact hh.mem (List.mem_map.mpr ⟨q,hq,rfl⟩)
  unfold MaskFeasible
  rw[map_pairs_equal a p mask hap hh']
  exact hp.map _
theorem map_eq_pairs (a p : List Int) (mask : Int) (h:MaskedLeft a mask=MaskedComplementRight p mask) : Forall2 (fun x y=>Z.land x mask=Z.land (Z.lnot y) mask) a p := by
  induction a generalizing p with
  | nil => cases p with
    | nil => exact .nil
    | cons y p => contradiction
  | cons x a ih =>
    cases p with
    | nil => contradiction
    | cons y p =>
      change Z.land x mask::MaskedLeft a mask=Z.land (Z.lnot y) mask::MaskedComplementRight p mask at h
      exact .cons (List.cons.inj h).1 (ih p (List.cons.inj h).2)
theorem mask_pairing (a b : List Int) (mask : Int) (h:MaskFeasible a b mask) : ∃ p,p.Perm b ∧ Forall2 (fun x y=>Z.land x mask=Z.land (Z.lnot y) mask) a p := by
  have he:=congrArg (fun R=>R (MaskedLeft a mask) b) (List.eq_map_comp_perm (fun y:Int=>Z.land (Z.lnot y) mask))
  have hx:∃ p:List Int,MaskedLeft a mask=p.map (fun y=>Z.land (Z.lnot y) mask) ∧ p.Perm b := Eq.mpr he h
  obtain ⟨p,hmap,hp⟩:=hx
  exact ⟨p,hp,map_eq_pairs a p mask hmap⟩
theorem paired_andlist (a p : List Int) (mask : Int) (hm:0≤mask ∧ mask<Z.pow 2 30) (h:Forall2 (fun x y=>Z.land x mask=Z.land (Z.lnot y) mask) a p) : Z.land mask (AndList30 ((combine a p).map (fun q=>Z.lxor q.1 q.2)))=mask := by
  induction h with
  | nil => change Z.land mask (Z.pow 2 30-1)=mask;rw[mask30];exact Int.emod_eq_of_lt hm.1 hm.2
  | @cons x y a p hxy h ih =>
    change Z.land mask (Z.land (Z.lxor x y) (AndList30 ((combine a p).map (fun q=>Z.lxor q.1 q.2))))=mask
    rw[Z.land_assoc,paired_xor x y mask hxy,ih]
theorem land_le_right (x y : Int) (hx:0≤x) (hy:0≤y) : Z.land x y≤y := by
  cases x with
  | negSucc n => omega
  | ofNat n => cases y with
    | negSucc m => omega
    | ofNat m => change (Nat.land n m:Int)≤(m:Int);exact_mod_cast (show Nat.land n m≤m from Nat.and_le_right)
theorem feasible_extension (a b : List Int) (mask : Int) (hm:0≤mask ∧ mask<Z.pow 2 30) (hf:MaskFeasible a b mask) : ∃ v,AndCandidate a b v ∧ mask≤v := by
  obtain ⟨p,hp,hpair⟩:=mask_pairing a b mask hf
  let v:=AndList30 ((combine a p).map (fun q=>Z.lxor q.1 q.2))
  have hv:0≤v := (andlist_range _).1
  have he:Z.land mask v=mask := paired_andlist a p mask hm hpair
  exact ⟨v,⟨p,hp,rfl⟩,by have hh:=land_le_right mask v hm.1 hv;rw[he] at hh;exact hh⟩

theorem sub_snoc (s : List Int) (i : Int) (hi:0≤i ∧ i<Zlength s) : sublist 0 (i+1) s=sublist 0 i s++[Znth i s 0] := by
  rw[sublist_split 0 (i+1) i s ⟨by omega,hi.1⟩ ⟨by omega,by omega⟩,sublist_single 0 i s hi]
theorem buffers_step (a b : List Int) (mask : Int) (ka kb : List Int) (i : Int) (hi:0≤i ∧ i<Zlength a) (hlen:Zlength b=Zlength a) (h:MaskedBuffersPrefix a b mask ka kb i) :
    MaskedBuffersPrefix a b mask (ka++[Z.land (Znth i a 0) mask]) (kb++[Z.land (Z.lnot (Znth i b 0)) mask]) (i+1) := by
  obtain ⟨rfl,rfl⟩:=h
  unfold MaskedBuffersPrefix MaskedLeft MaskedComplementRight
  rw[sub_snoc a i hi,sub_snoc b i (by omega),List.map_append,List.map_append]
  exact ⟨rfl,rfl⟩
theorem buffers_complete (a b : List Int) (mask : Int) (ka kb : List Int) (hlen:Zlength b=Zlength a) (h:MaskedBuffersPrefix a b mask ka kb (Zlength a)) : ka=MaskedLeft a mask ∧ kb=MaskedComplementRight b mask := by
  unfold MaskedBuffersPrefix at h
  rw[sublist_self a (Zlength a) rfl,sublist_self b (Zlength a) hlen.symm] at h;exact h
theorem prefix_equal_step (a b : List Int) (i : Int) (ha:0≤i ∧ i<Zlength a) (hb:i<Zlength b) (hp:sublist 0 i a=sublist 0 i b) (hn:Znth i a 0=Znth i b 0) : sublist 0 (i+1) a=sublist 0 (i+1) b := by
  rw[sub_snoc a i ha,sub_snoc b i ⟨ha.1,hb⟩,hp,hn]
theorem left_eq (x k : Int) (hk:0≤k) : Z.shiftl x k=x<<<k.toNat := by cases k <;> first | rfl | omega
theorem right_eq (x k : Int) (hk:0≤k) : Z.shiftr x k=x>>>k.toNat := by
  cases k with
  | negSucc k => omega
  | ofNat k => cases k with
    | zero => change x<<<0=x>>>0;rw[Int.shiftLeft_zero,Int.shiftRight_zero]
    | succ k => rfl
theorem right_nonneg (x k : Int) (hx:0≤x) (hk:0≤k) : 0≤Z.shiftr x k := by rw[right_eq x k hk];exact Int.le_shiftRight_of_nonneg hx
theorem shift_cancel (x k : Int) (hk:0≤k) : Z.shiftr (Z.shiftl x k) k=x := by rw[right_eq _ k hk,left_eq x k hk];exact Int.shiftLeft_shiftRight_cancel x k.toNat
theorem left_add (x k : Int) (hk:0≤k) : Z.shiftl x (k+1)=Z.shiftl (Z.shiftl x 1) k := by
  rw[left_eq x (k+1) (by omega),left_eq _ k hk,left_eq x 1 (by omega)]
  have he:(k+1).toNat=1+k.toNat := by omega
  rw[he,Int.shiftLeft_add];rfl
theorem shift_one (x : Int) : Z.shiftl x 1=2*x := by change x<<<1=2*x;rw[Int.shiftLeft_eq];ring
theorem shifted_or (x y k : Int) (hx:0≤x) (hy:0≤y) (hk:0≤k) : Z.lor (Z.shiftl x k) (Z.shiftl y k)=Z.shiftl (Z.lor x y) k := by
  rw[left_eq x k hk,left_eq y k hk,left_eq _ k hk]
  cases x with
  | negSucc n => omega
  | ofNat n => cases y with
    | negSucc m => omega
    | ofNat m =>
      change Int.ofNat (Nat.lor (n<<<k.toNat) (m<<<k.toNat))=Int.ofNat ((Nat.lor n m)<<<k.toNat)
      exact congrArg Int.ofNat Nat.shiftLeft_or_distrib.symm
theorem lor_one (q : Int) (hq:0≤q) : Z.lor (Z.shiftl q 1) 1=2*q+1 := by
  cases q with
  | negSucc n => omega
  | ofNat n =>
    have h:=Nat.shiftLeft_add_eq_or_of_lt (i:=1) (b:=1) (by decide) n
    have h':Nat.lor (n<<<1) 1=(n<<<1)+1 := h.symm
    change Int.ofNat (Nat.lor (n<<<1) 1)=2*(n:Int)+1
    rw[h',Nat.shiftLeft_eq]
    change ((n*2^1+1:Nat):Int)=2*(n:Int)+1
    omega
theorem right_adjacent (x k : Int) (hk:0≤k) : 2*Z.shiftr x (k+1)≤Z.shiftr x k ∧ Z.shiftr x k≤2*Z.shiftr x (k+1)+1 := by
  have he:Z.shiftr x (k+1)=(Z.shiftr x k)>>>1 := by
    rw[right_eq x (k+1) (by omega),right_eq x k hk]
    have hk':(k+1).toNat=k.toNat+1 := by omega
    rw[hk',Int.shiftRight_add]
  rw[he,Int.shiftRight_eq_div_pow]
  change 2*(Z.shiftr x k/2)≤Z.shiftr x k ∧ Z.shiftr x k≤2*(Z.shiftr x k/2)+1
  omega
theorem take_properties (ans k : Int) (ha:0≤ans) (hk:0≤k)
    (hn:ans=Z.shiftl (Z.shiftr ans (k+1)) (k+1)) :
    Z.lor ans (Z.shiftl 1 k)=Z.shiftl (Z.shiftr (Z.lor ans (Z.shiftl 1 k)) k) k ∧
    Z.shiftr (Z.lor ans (Z.shiftl 1 k)) k=2*Z.shiftr ans (k+1)+1 := by
  let q:=Z.shiftr ans (k+1)
  have hq:0≤q := right_nonneg ans (k+1) ha (by omega)
  have he:Z.lor ans (Z.shiftl 1 k)=Z.shiftl (2*q+1) k := by
    calc
      _ = Z.lor (Z.shiftl q (k+1)) (Z.shiftl 1 k) := congrArg (fun x=>Z.lor x (Z.shiftl 1 k)) hn
      _ = Z.shiftl (Z.lor (Z.shiftl q 1) 1) k := by rw[left_add q k hk,shifted_or _ 1 k (by rw[shift_one];omega) (by omega) hk]
      _ = _ := by rw[lor_one q hq]
  have hr:Z.shiftr (Z.lor ans (Z.shiftl 1 k)) k=2*q+1 := by rw[he,shift_cancel _ k hk]
  exact ⟨by rw[hr];exact he,hr⟩
theorem skip_properties (ans k : Int) (hk:0≤k)
    (hn:ans=Z.shiftl (Z.shiftr ans (k+1)) (k+1)) : ans=Z.shiftl (Z.shiftr ans k) k ∧ Z.shiftr ans k=2*Z.shiftr ans (k+1) := by
  let q:=Z.shiftr ans (k+1)
  have he:ans=Z.shiftl (2*q) k := hn.trans (by rw[left_add _ k hk,shift_one])
  have hr:Z.shiftr ans k=2*q := by rw[he,shift_cancel _ k hk]
  exact ⟨by rw[hr];exact he,hr⟩
theorem test_right (x k i : Int) (hx:0≤x) (hk:0≤k) (hi:0≤i) : Z.testbit (Z.shiftr x k) i=Z.testbit x (i+k) := by
  rw[right_eq x k hk]
  cases x with
  | negSucc x => omega
  | ofNat x => cases i with
    | negSucc i => omega
    | ofNat i => cases k with
      | negSucc k => omega
      | ofNat k =>
        change Nat.testBit (x>>>k) i=Nat.testBit x (i+k)
        rw[Nat.testBit_shiftRight,Nat.add_comm]
theorem test_left_low (x k i : Int) (hx:0≤x) (hk:0≤k) (hi:0≤i ∧ i<k) : Z.testbit (Z.shiftl x k) i=false := by
  rw[left_eq x k hk]
  cases x with
  | negSucc x => omega
  | ofNat x => cases i with
    | negSucc i => omega
    | ofNat i =>
      change Nat.testBit (x<<<k.toNat) i=false
      change 0≤(i:Int) ∧ (i:Int)<k at hi
      rw[Nat.testBit_shiftLeft]
      simp only[show ¬k.toNat≤i by omega,decide_false,Bool.false_and]
theorem normalized_mask (v mask k : Int) (hv:0≤v) (hm:0≤mask) (hk:0≤k)
    (hn:mask=Z.shiftl (Z.shiftr mask k) k) (hp:Z.shiftr v k=Z.shiftr mask k) : Z.land v mask=mask := by
  apply Z.bits_inj'
  intro i hi
  rw[Z.land_spec]
  by_cases hil:i<k
  · have hb:Z.testbit mask i=false := by rw[hn];exact test_left_low _ k i (right_nonneg mask k hm hk) hk ⟨hi,hil⟩
    rw[hb,Bool.and_false]
  · have he:=congrArg (fun x=>Z.testbit x (i-k)) hp
    dsimp only at he
    rw[test_right v k (i-k) hv hk (by omega),test_right mask k (i-k) hm hk (by omega)] at he
    have hi':i-k+k=i := by omega
    rw[hi'] at he
    rw[he,Bool.and_self]
theorem or_nonneg (x y : Int) (hx:0≤x) (hy:0≤y) : 0≤Z.lor x y := by
  cases x <;> cases y <;> first | exact Int.natCast_nonneg _ | omega
theorem one_shift_range (k : Int) (hk:0≤k ∧ k≤29) : 0≤Z.shiftl 1 k ∧ Z.shiftl 1 k<Z.pow 2 30 := by
  rw[left_eq 1 k hk.1,Int.shiftLeft_eq']
  have h:2^k.toNat<2^30 := Nat.pow_lt_pow_of_lt (by decide) (by omega)
  change 2^k.toNat<1073741824 at h
  simp only[Int.one_mul]
  change (0:Int)≤((2^k.toNat:Nat):Int) ∧ ((2^k.toNat:Nat):Int)<1073741824
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast h⟩
theorem trial_range (ans k : Int) (ha:0≤ans ∧ ans<Z.pow 2 30) (hk:0≤k ∧ k≤29) : 0≤Z.lor ans (Z.shiftl 1 k) ∧ Z.lor ans (Z.shiftl 1 k)<Z.pow 2 30 := by
  have hs:=one_shift_range k hk
  have ha':Z.land ans (Z.pow 2 30-1)=ans := by rw[mask30];exact Int.emod_eq_of_lt ha.1 ha.2
  have hs':Z.land (Z.shiftl 1 k) (Z.pow 2 30-1)=Z.shiftl 1 k := by rw[mask30];exact Int.emod_eq_of_lt hs.1 hs.2
  have hd:Z.land (Z.lor ans (Z.shiftl 1 k)) (Z.pow 2 30-1)=Z.lor ans (Z.shiftl 1 k) := by
    apply Z.bits_inj'
    intro i hi
    have haB:=congrArg (fun x=>Z.testbit x i) ha'
    have hsB:=congrArg (fun x=>Z.testbit x i) hs'
    simp only[Z.land_spec] at haB hsB
    simp only[Z.land_spec,Z.lor_spec]
    cases hx:Z.testbit ans i <;> cases hy:Z.testbit (Z.shiftl 1 k) i <;> cases hm:Z.testbit (Z.pow 2 30-1) i
    all_goals simp only[hx,hy,hm,Bool.false_and,Bool.true_and,Bool.and_false,Bool.and_true,Bool.false_or,Bool.true_or,Bool.or_true,Bool.or_false,Bool.false_eq_true,Bool.true_eq_false] at haB hsB ⊢
    all_goals assumption
  rw[mask30] at hd
  change 0≤Z.lor ans (Z.shiftl 1 k) ∧ Z.lor ans (Z.shiftl 1 k)<1073741824
  omega
theorem greedy_take (a b : List Int) (k ans : Int) (hk:0≤k) (ha:0≤ans) (h:GreedyMaskPrefixOptimal a b k ans) (hf:MaskFeasible a b (Z.lor ans (Z.shiftl 1 k))) : GreedyMaskPrefixOptimal a b (k-1) (Z.lor ans (Z.shiftl 1 k)) := by
  have ht:=take_properties ans k ha hk h.2.1
  have he:k-1+1=k := by omega
  refine ⟨hf,?_,?_⟩
  · rw[he];exact ht.1
  · intro v hv;rw[he]
    have ho:=h.2.2 v hv;have hb:=right_adjacent v k hk;omega
theorem greedy_skip (a b : List Int) (k ans : Int) (hk:0≤k) (ha:0≤ans) (hlen:Zlength a=Zlength b) (h:GreedyMaskPrefixOptimal a b k ans) (hf:¬MaskFeasible a b (Z.lor ans (Z.shiftl 1 k))) : GreedyMaskPrefixOptimal a b (k-1) ans := by
  have ht:=take_properties ans k ha hk h.2.1
  have hs:=skip_properties ans k hk h.2.1
  have he:k-1+1=k := by omega
  refine ⟨h.1,?_,?_⟩
  · rw[he];exact hs.1
  · intro v hv;rw[he]
    have ho:=h.2.2 v hv;have hb:=right_adjacent v k hk
    by_contra hn
    have hp:Z.shiftr v k=Z.shiftr (Z.lor ans (Z.shiftl 1 k)) k := by omega
    have hv0:0≤v := (candidate_range a b v hv).1
    have hm0:0≤Z.lor ans (Z.shiftl 1 k) := or_nonneg ans _ ha (by rw[left_eq 1 k hk,Int.shiftLeft_eq'];positivity)
    exact hf (candidate_feasible a b v _ hlen hv (normalized_mask v _ k hv0 hm0 hk ht.1 hp))
theorem right_zero (x : Int) : Z.shiftr x 0=x := by rw[right_eq x 0 (by omega)];exact Int.shiftRight_zero x
theorem greedy_complete (a b : List Int) (ans : Int) (ha:0≤ans ∧ ans<Z.pow 2 30) (h:GreedyMaskPrefixOptimal a b (-1) ans) : Spec a b ans := by
  obtain ⟨v,hv,hav⟩:=feasible_extension a b ans ha h.1
  have hb:∀ v,AndCandidate a b v → v≤ans := by
    intro v hv;have hh:=h.2.2 v hv
    change Z.shiftr v 0≤Z.shiftr ans 0 at hh
    simpa only[right_zero] using hh
  have he:v=ans := by have hh:=hb v hv;omega
  subst v
  exact ⟨ans,⟨hv,hb⟩,rfl⟩

theorem sorted_aux_le (xs : List Int) (start x : Int) (h:AUXLib.increasing_aux xs start) (hx:x∈xs) : start≤x := by
  induction xs generalizing start with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y xs ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.1
    · exact le_trans h.1 (ih y h.2 hx)
theorem sorted_tail (x : Int) (xs : List Int) (h:AUXLib.increasing (x::xs)) : AUXLib.increasing xs := by cases xs with
  | nil => trivial
  | cons y xs => exact h.2
theorem sorted_head_le (x : Int) (xs : List Int) (h:AUXLib.increasing (x::xs)) (y : Int) (hy:y∈x::xs) : x≤y := by
  rcases List.mem_cons.mp hy with rfl|hy
  · exact le_refl _
  · exact sorted_aux_le xs x y h hy
theorem sorted_unique (a b : List Int) (ha:AUXLib.increasing a) (hb:AUXLib.increasing b) (hp:a.Perm b) : a=b := by
  induction a generalizing b with
  | nil =>
    have hl:=hp.length_eq
    cases b with
    | nil => rfl
    | cons y b => simp only[List.length_nil,List.length_cons] at hl;omega
  | cons x a ih =>
    cases b with
    | nil => have hl:=hp.length_eq;simp only[List.length_nil,List.length_cons] at hl;omega
    | cons y b =>
      have hxy:=sorted_head_le x a ha y (hp.mem_iff.mpr (List.mem_cons_self))
      have hyx:=sorted_head_le y b hb x (hp.mem_iff.mp (List.mem_cons_self))
      have he:x=y := by omega
      subst y
      exact congrArg (List.cons x) (ih b (sorted_tail x a ha) (sorted_tail x b hb) (List.Perm.cons_inv hp))
theorem perm_length (a b : List Int) (hp:a.Perm b) : Zlength a=Zlength b := congrArg Int.ofNat hp.length_eq
theorem map_length (f : Int → Int) (xs : List Int) : Zlength (xs.map f)=Zlength xs := congrArg Int.ofNat (List.length_map f)
theorem sorted_lengths (a b ka kb sa sb : List Int) (mask n : Int) (ha:n=Zlength a) (hb:Zlength b=n) (h:MaskedBuffersPrefix a b mask ka kb n) (hpa:ka.Perm sa) (hpb:kb.Perm sb) : Zlength sa=n ∧ Zlength sb=n := by
  have h':MaskedBuffersPrefix a b mask ka kb (Zlength a) := ha ▸ h
  obtain ⟨hka,hkb⟩:=buffers_complete a b mask ka kb (by omega) h'
  have hla:=perm_length ka sa hpa;have hlb:=perm_length kb sb hpb
  have hka':Zlength ka=Zlength a := by rw[hka];exact map_length _ a
  have hkb':Zlength kb=Zlength b := by rw[hkb];exact map_length _ b
  omega
theorem sorted_complete (a b ka kb sa sb : List Int) (mask n : Int) (ha:n=Zlength a) (hb:Zlength b=n) (h:MaskedBuffersPrefix a b mask ka kb n) (hpa:ka.Perm sa) (hpb:kb.Perm sb) (he:sublist 0 n sa=sublist 0 n sb) : MaskFeasible a b mask := by
  have hl:=sorted_lengths a b ka kb sa sb mask n ha hb h hpa hpb
  rw[sublist_self sa n hl.1.symm,sublist_self sb n hl.2.symm] at he
  have h':MaskedBuffersPrefix a b mask ka kb (Zlength a) := ha ▸ h
  obtain ⟨hka,hkb⟩:=buffers_complete a b mask ka kb (by omega) h'
  unfold MaskFeasible
  rw[←hka,←hkb]
  exact hpa.trans (he ▸ hpb.symm)
theorem sorted_mismatch (a b ka kb sa sb : List Int) (mask n i : Int) (ha:n=Zlength a) (hb:Zlength b=n) (h:MaskedBuffersPrefix a b mask ka kb n) (hpa:ka.Perm sa) (hpb:kb.Perm sb) (hsa:AUXLib.increasing sa) (hsb:AUXLib.increasing sb) (he:Znth i sa 0≠Znth i sb 0) : ¬MaskFeasible a b mask := by
  intro hf
  have h':MaskedBuffersPrefix a b mask ka kb (Zlength a) := ha ▸ h
  obtain ⟨hka,hkb⟩:=buffers_complete a b mask ka kb (by omega) h'
  have hp:ka.Perm kb := by rw[hka,hkb];exact hf
  have heq:=sorted_unique sa sb hsa hsb (hpa.symm.trans (hp.trans hpb))
  exact he (congrArg (fun xs=>Znth i xs 0) heq)
theorem feasible_zero (a b : List Int) (hlen:Zlength a=Zlength b) : MaskFeasible a b 0 := by
  have he:MaskedLeft a 0=MaskedComplementRight b 0 := by
    induction a generalizing b with
    | nil => cases b with
      | nil => rfl
      | cons y b => rw[Zlength_nil,Zlength_cons] at hlen;have hb:=Zlength_nonneg b;omega
    | cons x a ih => cases b with
      | nil => rw[Zlength_nil,Zlength_cons] at hlen;have ha:=Zlength_nonneg a;omega
      | cons y b =>
        change Z.land x 0::MaskedLeft a 0=Z.land (Z.lnot y) 0::MaskedComplementRight b 0
        rw[Z.land_zero,Z.land_zero,ih b (by rw[Zlength_cons,Zlength_cons] at hlen;omega)]
  unfold MaskFeasible
  rw[he]
theorem greedy_initial (a b : List Int) (hlen:Zlength a=Zlength b) : GreedyMaskPrefixOptimal a b 29 0 := by
  refine ⟨feasible_zero a b hlen,?_,?_⟩
  · rfl
  · intro v hv
    have hb:=candidate_range a b v hv
    change 0≤v ∧ v<1073741824 at hb
    change Z.shiftr v 30≤Z.shiftr 0 30
    rw[right_eq v 30 (by omega)]
    change v>>>30≤0
    rw[Int.shiftRight_eq_div_pow]
    change v/1073741824≤0
    omega

theorem shift_unsigned (k : Int) (hk:0≤k ∧ k≤29) : SimpleC.SL.IntLib.unsigned_last_nbits (Z.shiftl 1 k) 32=Z.shiftl 1 k := by
  have h:=one_shift_range k hk
  change 0≤Z.shiftl 1 k ∧ Z.shiftl 1 k<1073741824 at h
  exact SimpleC.SL.IntLib.unsigned_last_nbits_eq _ _ ⟨h.1,by change Z.shiftl 1 k<4294967296;omega⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib
