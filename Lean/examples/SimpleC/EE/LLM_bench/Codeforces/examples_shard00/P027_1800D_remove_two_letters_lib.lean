import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import AUXLib.CoqList
import SumLib.ZRange
import SumLib.ListMember
import Batteries.Data.List.Perm
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_lib
open AUXLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

def removal (s : List Int) (i : Int) : List Int := sublist 0 i s++sublist (i+2) (Zlength s) s
def ObtainedByRemovingTwo (s result : List Int) : Prop := ∃ i, (0≤i ∧ i<Zlength s-1) ∧ result=removal s i
def Pre (s : List Int) : Prop := (3≤Zlength s ∧ Zlength s≤200000) ∧ Forall (fun c => 97≤c ∧ c≤122) s
def ResultSet (s result : List Int) : Prop :=
  (Zlength result=Zlength s-2 ∧ Forall (fun c => 97≤c ∧ c<123) result) ∧ ObtainedByRemovingTwo s result

noncomputable instance finite_results (s : List Int) : SumLib.Finite (ResultSet s) where
  enum := (AUXLib.CoqList.nodup inferInstance ((SumLib.Zrange 0 (Zlength s-1)).map (removal s))).filter (fun r => decide (ResultSet s r))
  enum_ok := by
    intro result
    simp only [List.mem_filter,AUXLib.CoqList.nodup_In,List.mem_map,decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := h.2
      exact ⟨⟨i,(SumLib.In_Zrange _ _ _).mp hi,he.symm⟩,h⟩
    · exact fun h => h.2
  enum_nodup := (AUXLib.CoqList.NoDup_nodup _ _).filter _

noncomputable def Spec (s : List Int) (out : Int) : Prop := out=SumLib.sum (ResultSet s) (fun _ => 1)
noncomputable def EqualGapTwoCount (s : List Int) (upto : Int) : Int :=
  SumLib.sum (fun i : Int => (0≤i ∧ i<upto) ∧ Znth i s 0=Znth (i+2) s 0) (fun _ => 1)

theorem count_as_sum (low high : Int) (P : Int → Prop) :
    SumLib.sum (fun i => (low≤i ∧ i<high) ∧ P i) (fun _ => 1) =
    SumLib.sum (fun i => low≤i ∧ i<high) (fun i => if P i then 1 else 0) := by
  classical
  simp only [SumLib.sum,SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range]
  generalize SumLib.Zrange low high=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x
    · simp only [List.filter_cons,h,decide_true,↓reduceIte,List.foldr_cons,ih]
    · simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]

theorem gap_bounds (s : List Int) (upto : Int) (hu : 0≤upto) : 0≤EqualGapTwoCount s upto ∧ EqualGapTwoCount s upto≤upto := by
  unfold EqualGapTwoCount
  rw [count_as_sum]
  have hb := SumLib.sum_Z_range_bounds 0 upto (fun i => @ite Int (Znth i s 0=Znth (i+2) s 0) (Classical.propDecidable _) 1 0) 0 1 hu (by intro i hi;dsimp only;split <;> omega)
  exact ⟨by simpa only [Int.sub_zero,Int.mul_zero] using hb.1,by simpa only [Int.sub_zero,Int.mul_one] using hb.2⟩

theorem gap_step_eq (s : List Int) (i : Int) (hi : 0≤i) (he : Znth i s 0=Znth (i+2) s 0) :
    EqualGapTwoCount s (i+1)=EqualGapTwoCount s i+1 := by
  unfold EqualGapTwoCount
  rw [count_as_sum,count_as_sum,SumLib.sum_Z_range_extend_right 0 i _ hi]
  simp only [he,↓reduceIte]

theorem gap_step_ne (s : List Int) (i : Int) (hi : 0≤i) (he : Znth i s 0≠Znth (i+2) s 0) :
    EqualGapTwoCount s (i+1)=EqualGapTwoCount s i := by
  unfold EqualGapTwoCount
  rw [count_as_sum,count_as_sum,SumLib.sum_Z_range_extend_right 0 i _ hi]
  simp only [he,↓reduceIte,Int.add_zero]

theorem removal_length (s : List Int) (i : Int) (hi : 0≤i ∧ i<Zlength s-1) : Zlength (removal s i)=Zlength s-2 := by
  unfold removal
  rw [Zlength_app]
  have h1 : Zlength (sublist 0 i s)=i := ListLib.Zlength_sublist0 i s (by change 0≤i ∧ i≤Zlength s;omega)
  have h2 : Zlength (sublist (i+2) (Zlength s) s)=Zlength s-(i+2) := ListLib.Zlength_sublist _ _ _ (by omega) (by rfl)
  rw [h1,h2];omega

theorem removal_nth (s : List Int) (i k : Int) (hi : 0≤i ∧ i<Zlength s-1) (hk : 0≤k ∧ k<Zlength s-2) :
    Znth k (removal s i) 0=if k<i then Znth k s 0 else Znth (k+2) s 0 := by
  have hl : Zlength (sublist 0 i s)=i := ListLib.Zlength_sublist0 i s (by change 0≤i ∧ i≤Zlength s;omega)
  unfold removal
  by_cases hki : k<i
  · rw [if_pos hki]
    have he : Znth k (sublist 0 i s++sublist (i+2) (Zlength s) s) 0=Znth k (sublist 0 i s) 0 := ListLib.app_Znth1 0 _ _ _ (by change 0≤k ∧ k<Zlength (sublist 0 i s);omega)
    rw [he,Znth_sublist 0 0 k i s (by omega) (by omega),Int.add_zero]
  · rw [if_neg hki,app_Znth2 0 _ _ k (by omega),hl,Znth_sublist 0 (i+2) (k-i) (Zlength s) s (by omega) (by omega),show k-i+(i+2)=k+2 by omega]

theorem removal_lowercase (s : List Int) (i : Int) (hi : 0≤i ∧ i<Zlength s-1)
    (hc : Forall (fun c => 97≤c ∧ c<123) s) :
    Zlength (removal s i)=Zlength s-2 ∧ Forall (fun c => 97≤c ∧ c<123) (removal s i) := by
  refine ⟨removal_length s i hi,(Forall_Znth _ 0 _).mpr ?_⟩
  intro k hk
  rw [removal_length s i hi] at hk
  rw [removal_nth s i k hi hk]
  split
  · exact (Forall_Znth _ 0 s).mp hc k (by omega)
  · exact (Forall_Znth _ 0 s).mp hc (k+2) (by omega)

theorem removal_collision (s : List Int) (i j : Int) (hi : 0≤i ∧ i<Zlength s-1)
    (hj : 0≤j ∧ j<Zlength s-1) (hij : i<j) :
    removal s i=removal s j ↔ ∀ k, i≤k ∧ k<j → Znth k s 0=Znth (k+2) s 0 := by
  constructor
  · intro he k hk
    have hn := congrArg (fun l => Znth k l 0) he
    dsimp only at hn
    rw [removal_nth s i k hi (by omega),removal_nth s j k hj (by omega),if_neg (by omega : ¬k<i),if_pos hk.2] at hn
    exact hn.symm
  · intro hc
    apply (ListLib.list_eq_ext (removal s i) (removal s j) 0).mpr
    refine ⟨?_,?_⟩
    · change Zlength (removal s i)=Zlength (removal s j)
      rw [removal_length s i hi,removal_length s j hj]
    · intro k hk
      change 0≤k ∧ k<Zlength (removal s i) at hk
      rw [removal_length s i hi] at hk
      change Znth k (removal s i) 0=Znth k (removal s j) 0
      rw [removal_nth s i k hi hk,removal_nth s j k hj hk]
      by_cases hki : k<i
      · rw [if_pos hki,if_pos (by omega : k<j)]
      · rw [if_neg hki]
        by_cases hkj : k<j
        · rw [if_pos hkj];exact (hc k (by omega)).symm
        · rw [if_neg hkj]

def Representative (s : List Int) (r : Int) : Prop :=
  (0≤r ∧ r<Zlength s-1) ∧ (r=0 ∨ Znth (r-1) s 0≠Znth (r+1) s 0)

theorem representative_exists (s : List Int) (i : Int) (hi : 0≤i ∧ i<Zlength s-1) :
    ∃ r, Representative s r ∧ r≤i ∧ removal s r=removal s i := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  induction n with
  | zero => exact ⟨0,⟨hi,Or.inl rfl⟩,Int.le_refl _,rfl⟩
  | succ n ih =>
    by_cases he : Znth ((n:Int)) s 0=Znth ((n:Int)+2) s 0
    · obtain ⟨r,hr,hri,hrem⟩ := ih (by omega)
      refine ⟨r,hr,by omega,hrem.trans ?_⟩
      apply (removal_collision s (n:Int) ((n+1:Nat):Int) (by omega) hi (by omega)).mpr
      intro k hk
      have hk' : k=(n:Int) := by omega
      subst k;exact he
    · refine ⟨((n+1:Nat):Int),⟨hi,Or.inr ?_⟩,Int.le_refl _,rfl⟩
      convert he using 1 <;> congr 1 <;> omega

theorem representative_injective (s : List Int) (i j : Int) (hi : Representative s i) (hj : Representative s j)
    (he : removal s i=removal s j) : i=j := by
  by_cases hij : i<j
  · have hh := (removal_collision s i j hi.1 hj.1 hij).mp he (j-1) (by have := hi.1;omega)
    rw [show j-1+2=j+1 by omega] at hh
    rcases hj.2 with hz|hn
    · have := hi.1;omega
    · exact False.elim (hn hh)
  · by_cases hji : j<i
    · have hh := (removal_collision s j i hj.1 hi.1 hji).mp he.symm (i-1) (by have := hj.1;omega)
      rw [show i-1+2=i+1 by omega] at hh
      rcases hi.2 with hz|hn
      · have := hj.1;omega
      · exact False.elim (hn hh)
    · omega
private theorem nodup_map_on {A B : Type} (f : A → B) (xs : List A) (hn : xs.Nodup)
    (hi : ∀ x y, x∈xs → y∈xs → f x=f y → x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      have hxy := hi x y List.mem_cons_self (List.mem_cons_of_mem _ hy) he.symm
      exact hnot (hxy.symm ▸ hy)
    · exact ih hnd (fun u v hu hv he => hi u v (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv) he)


private theorem fold_ones {A : Type} (xs : List A) : xs.foldr (fun _ (acc : Int) => 1+acc) 0=(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,List.length_cons,ih];omega


private theorem card_bijection {A B : Type} (P : A → Prop) (Q : B → Prop)
    [SumLib.Finite P] [SumLib.Finite Q] (f : A → B)
    (hm : ∀ x, P x → Q (f x)) (hs : ∀ y, Q y → ∃ x, P x ∧ f x=y)
    (hi : ∀ x y, P x → P y → f x=f y → x=y) :
    SumLib.sum P (fun _ => 1)=SumLib.sum Q (fun _ => 1) := by
  let xs := SumLib.enum (P:=P)
  let ys := SumLib.enum (P:=Q)
  have hx : xs.Nodup := SumLib.enum_nodup
  have hy : ys.Nodup := SumLib.enum_nodup
  have hmap : (xs.map f).Nodup := nodup_map_on f xs hx (fun x y hx hy he => hi x y ((SumLib.enum_ok x).mpr hx) ((SumLib.enum_ok y).mpr hy) he)
  have hmem : ∀ y, y∈xs.map f ↔ y∈ys := by
    intro y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact (SumLib.enum_ok _).mp (hm x ((SumLib.enum_ok x).mpr hx))
    · intro h
      obtain ⟨x,hx,he⟩ := hs y ((SumLib.enum_ok y).mpr h)
      exact List.mem_map.mpr ⟨x,(SumLib.enum_ok x).mp hx,he⟩
  have h1 := List.Subperm.length_le (List.subperm_of_subset hmap (fun y hy => (hmem y).mp hy))
  have h2 := List.Subperm.length_le (List.subperm_of_subset hy (fun y hy => (hmem y).mpr hy))
  rw [List.length_map] at h1 h2
  have hlen : xs.length=ys.length := by omega
  unfold SumLib.sum
  rw [fold_ones,fold_ones]
  exact congrArg Int.ofNat hlen

noncomputable instance finite_representatives (s : List Int) : SumLib.Finite (Representative s) :=
  SumLib.finite_Z_range' 0 (Zlength s-1) (fun i => i=0 ∨ Znth (i-1) s 0≠Znth (i+1) s 0)

theorem representative_count (s : List Int) (hl : 3≤Zlength s) :
    SumLib.sum (Representative s) (fun _ => 1)=Zlength s-1-EqualGapTwoCount s (Zlength s-2) := by
  change SumLib.sum (fun i : Int => (0≤i ∧ i<Zlength s-1) ∧ (i=0 ∨ Znth (i-1) s 0≠Znth (i+1) s 0)) (fun _ => 1)=_
  unfold EqualGapTwoCount
  rw [count_as_sum,count_as_sum]
  let f := fun j : Int => @ite Int (j=0 ∨ Znth (j-1) s 0≠Znth (j+1) s 0) (Classical.propDecidable _) 1 0
  change SumLib.sum (fun j : Int => 0≤j ∧ j<Zlength s-1) f=_
  rw [SumLib.sum_Z_range_cons 0 (Zlength s-1) f (by omega)]
  have hf : f 0=1 := by dsimp only [f];rw [if_pos (Or.inl rfl)]
  rw [hf]
  have hshift := SumLib.sum_Z_range_shift_1 0 (Zlength s-2) f
  rw [show Zlength s-2+1=Zlength s-1 by omega] at hshift
  rw [hshift]
  have he : SumLib.sum (fun j : Int => 0≤j ∧ j<Zlength s-2) (fun j => f (j+1))=
      SumLib.sum (fun j : Int => 0≤j ∧ j<Zlength s-2) (fun j => 1-(@ite Int (Znth j s 0=Znth (j+2) s 0) (Classical.propDecidable _) 1 0)) := by
    apply SumLib.sum_Z_range_ext
    intro j hj
    dsimp only [f]
    rw [show j+1-1=j by omega,show j+1+1=j+2 by omega]
    by_cases hgap : Znth j s 0=Znth (j+2) s 0
    · rw [if_pos hgap,if_neg (by intro h;rcases h with hz|hn;omega;exact hn hgap)];rfl
    · rw [if_neg hgap,if_pos (Or.inr hgap)];rfl
  rw [he,SumLib.sum_Z_range_sub,SumLib.sum_Z_range_const 0 (Zlength s-2) 1 (by omega)]
  ring

theorem removal_spec_count (s : List Int) (hl : 3≤Zlength s)
    (hc : Forall (fun c => 97≤c ∧ c≤122) s) : Spec s (Zlength s-1-EqualGapTwoCount s (Zlength s-2)) := by
  have hchars : Forall (fun c => 97≤c ∧ c<123) s := by
    apply (Forall_Znth _ 0 s).mpr
    intro k hk
    have := (Forall_Znth _ 0 s).mp hc k hk
    omega
  unfold Spec
  rw [←representative_count s hl]
  apply card_bijection (Representative s) (ResultSet s) (removal s)
  · intro i hi
    exact ⟨removal_lowercase s i hi.1 hchars,i,hi.1,rfl⟩
  · intro result hr
    obtain ⟨i,hi,he⟩ := hr.2
    obtain ⟨r,hr,hle,hrem⟩ := representative_exists s i hi
    exact ⟨r,hr,hrem.trans he.symm⟩
  · exact representative_injective s

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_lib
