import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRect
import Batteries.Data.List.Perm
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_lib
open AUXLib

def Pre (_w _h _k : Int) : Prop := True
def RingCell (w h k row col : Int) : Prop :=
  (0≤row ∧ row<w) ∧ (0≤col ∧ col<h) ∧ ∃ i, (0≤i ∧ i<k) ∧
    (((row=2*i ∨ row=w-1-2*i) ∧ 2*i≤col ∧ col<h-2*i) ∨
     ((col=2*i ∨ col=h-1-2*i) ∧ 2*i≤row ∧ row<w-2*i))
noncomputable def Spec (w h k out : Int) : Prop :=
  out=SumLib.sum (fun z : Int => (0≤z ∧ z<w*h) ∧ RingCell w h k (Z.div z h) (Z.modulo z h)) (fun _ => 1)

def layer (w h j : Int) : List (Int×Int) :=
  (SumLib.Zrange (2*j) (h-2*j)).map (fun c => (2*j,c)) ++
  (SumLib.Zrange (2*j) (h-2*j)).map (fun c => (w-1-2*j,c)) ++
  (SumLib.Zrange (2*j+1) (w-1-2*j)).map (fun r => (r,2*j)) ++
  (SumLib.Zrange (2*j+1) (w-1-2*j)).map (fun r => (r,h-1-2*j))

private theorem mem_row (xs : List Int) (r x y : Int) : (x,y)∈xs.map (fun c => (r,c)) ↔ x=r ∧ y∈xs := by
  simp only [List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨c,hc,he,hcy⟩;subst c;exact ⟨he.symm,hc⟩
  · rintro ⟨rfl,hy⟩;exact ⟨y,hy,rfl,rfl⟩
private theorem mem_col (xs : List Int) (c x y : Int) : (x,y)∈xs.map (fun r => (r,c)) ↔ y=c ∧ x∈xs := by
  simp only [List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨r,hr,hrx,he⟩;subst r;exact ⟨he.symm,hr⟩
  · rintro ⟨rfl,hx⟩;exact ⟨x,hx,rfl,rfl⟩

theorem layer_mem (w h j r c : Int) (hj : 0≤j) (hw : 4*j≤w-3) (hh : 4*j≤h-3) :
    (r,c)∈layer w h j ↔ (0≤r ∧ r<w) ∧ (0≤c ∧ c<h) ∧
      (((r=2*j ∨ r=w-1-2*j) ∧ 2*j≤c ∧ c<h-2*j) ∨
       ((c=2*j ∨ c=h-1-2*j) ∧ 2*j≤r ∧ r<w-2*j)) := by
  simp only [layer,List.mem_append,mem_row,mem_col,←SumLib.In_Zrange]
  omega

private theorem nodup_col (c : Int) (xs : List Int) (hn : xs.Nodup) : (xs.map (fun r => (r,c))).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    refine ⟨?_,ih ht⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    have heq : y=x := congrArg Prod.fst he
    exact hx (heq ▸ hy)

theorem layer_nodup (w h j : Int) (hj : 0≤j) (hw : 4*j≤w-3) (hh : 4*j≤h-3) : (layer w h j).Nodup := by
  unfold layer
  rw [List.append_assoc,List.append_assoc]
  apply SumLib.NoDup_app_intro
  · exact SumLib.NoDup_map_pair_r _ _ (SumLib.NoDup_Zrange _ _)
  · apply SumLib.NoDup_app_intro
    · exact SumLib.NoDup_map_pair_r _ _ (SumLib.NoDup_Zrange _ _)
    · apply SumLib.NoDup_app_intro
      · exact nodup_col _ _ (SumLib.NoDup_Zrange _ _)
      · exact nodup_col _ _ (SumLib.NoDup_Zrange _ _)
      · intro ⟨r,c⟩ hx hy
        rw [mem_col,←SumLib.In_Zrange] at hx hy
        omega
    · intro ⟨r,c⟩ hx hy
      rw [mem_row,←SumLib.In_Zrange] at hx
      simp only [List.mem_append,mem_col,←SumLib.In_Zrange] at hy
      omega
  · intro ⟨r,c⟩ hx hy
    rw [mem_row,←SumLib.In_Zrange] at hx
    simp only [List.mem_append,mem_row,mem_col,←SumLib.In_Zrange] at hy
    omega

theorem unique_layer (w h k j l r c : Int) (hw : 4*k≤w+1) (hh : 4*k≤h+1)
    (hj : 0≤j ∧ j<k) (hl : 0≤l ∧ l<k)
    (hmj : (r,c)∈layer w h j) (hml : (r,c)∈layer w h l) : j=l := by
  have h1 := (layer_mem w h j r c hj.1 (by omega) (by omega)).mp hmj
  have h2 := (layer_mem w h l r c hl.1 (by omega) (by omega)).mp hml
  omega

def pairs (w h k : Int) : List (Int×Int) := (SumLib.Zrange 0 k).flatMap (layer w h)

theorem pairs_nodup (w h k : Int) (hw : 4*k≤w+1) (hh : 4*k≤h+1) : (pairs w h k).Nodup := by
  have haux : ∀ xs : List Int, xs.Nodup → (∀ j, j∈xs → 0≤j ∧ j<k) → (xs.flatMap (layer w h)).Nodup := by
    intro xs hn hr
    induction xs with
    | nil => exact .nil
    | cons a xs ih =>
      obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
      rw [List.flatMap_cons]
      have ha := hr a List.mem_cons_self
      apply SumLib.NoDup_app_intro
      · exact layer_nodup w h a ha.1 (by omega) (by omega)
      · exact ih hnd (fun j hj => hr j (List.mem_cons_of_mem _ hj))
      · intro ⟨r,c⟩ hx hy
        obtain ⟨b,hb,hbc⟩ := List.mem_flatMap.mp hy
        have he := unique_layer w h k a b r c hw hh ha (hr b (List.mem_cons_of_mem _ hb)) hx hbc
        exact hnot (he.symm ▸ hb)
  exact haux _ (SumLib.NoDup_Zrange 0 k) (fun j hj => (SumLib.In_Zrange 0 k j).mpr hj)

theorem range_length (lo hi : Int) (h : lo≤hi) : (SumLib.Zrange lo hi).length=(hi-lo).toNat := by
  have haux : ∀ n x, (SumLib.Zrange_aux x n).length=n := by
    intro n;induction n with
    | zero => intro x;rfl
    | succ n ih => intro x;change (SumLib.Zrange_aux (x+1) n).length+1=n+1;rw [ih]
  exact haux _ _

theorem layer_count (w h j : Int) (hw : 4*j≤w-3) (hh : 4*j≤h-3) :
    ((layer w h j).length:Int)=2*(w+h)-16*j-4 := by
  simp only [layer,List.length_append,List.length_map,range_length _ _ (show 2*j≤h-2*j by omega),range_length _ _ (show 2*j+1≤w-1-2*j by omega)]
  omega

theorem pairs_count (w h k : Int) (hk : 0≤k) (hw : 4*k≤w+1) (hh : 4*k≤h+1) :
    ((pairs w h k).length:Int)=2*k*(w+h-2)-8*k*(k-1) := by
  have haux : ∀ (n : Nat) (lo : Int), 0≤lo → lo+(n:Int)≤k →
      (((SumLib.Zrange_aux lo n).flatMap (layer w h)).length:Int)=
      (n:Int)*(2*(w+h)-16*lo-4)-8*(n:Int)*((n:Int)-1) := by
    intro n;induction n with
    | zero => intro lo hl hb;change (0:Int)=_;ring
    | succ n ih =>
      intro lo hl hb
      simp only [SumLib.Zrange_aux,List.flatMap_cons,List.length_append,Nat.cast_add]
      rw [layer_count w h lo (by omega) (by omega),ih (lo+1) (by omega) (by omega)]
      push_cast
      ring
  unfold pairs SumLib.Zrange
  rw [Int.sub_zero]
  rw [haux k.toNat 0 (by omega) (by omega)]
  rw [Int.toNat_of_nonneg hk]
  ring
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


theorem pairs_mem (w h k r c : Int) (hw : 4*k≤w+1) (hh : 4*k≤h+1) :
    (r,c)∈pairs w h k ↔ RingCell w h k r c := by
  unfold pairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j,hj,hmem⟩
    have hj' := (SumLib.In_Zrange 0 k j).mpr hj
    obtain ⟨hr,hc,hs⟩ := (layer_mem w h j r c hj'.1 (by omega) (by omega)).mp hmem
    exact ⟨hr,hc,j,hj',hs⟩
  · rintro ⟨hr,hc,j,hj,hs⟩
    exact ⟨j,(SumLib.In_Zrange 0 k j).mp hj,(layer_mem w h j r c hj.1 (by omega) (by omega)).mpr ⟨hr,hc,hs⟩⟩

theorem encode_divmod (r c h : Int) (hh : 0<h) (hc : 0≤c ∧ c<h) :
    Z.div (r*h+c) h=r ∧ Z.modulo (r*h+c) h=c := by
  constructor
  · unfold Z.div
    rw [Int.fdiv_eq_ediv_of_nonneg _ hh.le,Int.mul_add_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt hc.1 hc.2,Int.add_zero]
  · unfold Z.modulo
    rw [Int.fmod_eq_emod_of_nonneg _ hh.le,Int.add_comm,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hc.1 hc.2]

def encoded (w h k : Int) : List Int := (pairs w h k).map (fun p => p.1*h+p.2)

theorem encoded_nodup (w h k : Int) (hh0 : 0<h) (hw : 4*k≤w+1) (hh : 4*k≤h+1) : (encoded w h k).Nodup := by
  apply nodup_map_on _ _ (pairs_nodup w h k hw hh)
  intro ⟨r1,c1⟩ ⟨r2,c2⟩ h1 h2 he
  have hc1 := ((pairs_mem w h k r1 c1 hw hh).mp h1).2.1
  have hc2 := ((pairs_mem w h k r2 c2 hw hh).mp h2).2.1
  have hd1 := encode_divmod r1 c1 h hh0 hc1
  have hd2 := encode_divmod r2 c2 h hh0 hc2
  change r1*h+c1=r2*h+c2 at he
  have hr : r1=r2 := by rw [←hd1.1,←hd2.1,he]
  have hc : c1=c2 := by rw [←hd1.2,←hd2.2,he]
  exact Prod.ext hr hc

theorem encoded_mem (w h k z : Int) (hh0 : 0<h) (hw : 4*k≤w+1) (hh : 4*k≤h+1) :
    z∈encoded w h k ↔ (0≤z ∧ z<w*h) ∧ RingCell w h k (Z.div z h) (Z.modulo z h) := by
  unfold encoded
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨r,c⟩,hp,rfl⟩
    have hr := (pairs_mem w h k r c hw hh).mp hp
    have hrb := hr.1
    have hcb := hr.2.1
    have hd := encode_divmod r c h hh0 hcb
    refine ⟨?_,?_⟩
    · change 0≤r*h+c ∧ r*h+c<w*h
      have hnon := Int.mul_nonneg hr.1.1 hh0.le
      have hup := Int.mul_le_mul_of_nonneg_right (show r+1≤w by omega) hh0.le
      rw [Int.add_mul,Int.one_mul] at hup
      omega
    · change RingCell w h k (Z.div (r*h+c) h) (Z.modulo (r*h+c) h)
      rw [hd.1,hd.2];exact hr
  · intro hz
    refine ⟨(Z.div z h,Z.modulo z h),(pairs_mem w h k _ _ hw hh).mpr hz.2,?_⟩
    change Z.div z h*h+Z.modulo z h=z
    unfold Z.div Z.modulo
    rw [Int.fdiv_eq_ediv_of_nonneg _ hh0.le,Int.fmod_eq_emod_of_nonneg _ hh0.le,Int.mul_comm]
    exact Int.mul_ediv_add_emod z h

private theorem fold_ones {A : Type} (xs : List A) : xs.foldr (fun _ (acc : Int) => 1+acc) 0=(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,List.length_cons,ih];omega

theorem ring_cardinality (w h k : Int) (hh0 : 0<h) (hk : 0≤k) (hw : 4*k≤w+1) (hh : 4*k≤h+1) :
    Spec w h k (2*k*(w+h-2)-8*k*(k-1)) := by
  let P := fun z : Int => (0≤z ∧ z<w*h) ∧ RingCell w h k (Z.div z h) (Z.modulo z h)
  let xs := SumLib.enum (P:=P)
  have hnd : xs.Nodup := SumLib.enum_nodup
  have hnd' := encoded_nodup w h k hh0 hw hh
  have hmem : ∀ z, z∈xs ↔ z∈encoded w h k := by
    intro z
    exact (SumLib.enum_ok z).symm.trans (encoded_mem w h k z hh0 hw hh).symm
  have h1 := List.Subperm.length_le (List.subperm_of_subset hnd (fun z hz => (hmem z).mp hz))
  have h2 := List.Subperm.length_le (List.subperm_of_subset hnd' (fun z hz => (hmem z).mpr hz))
  have hlen : xs.length=(encoded w h k).length := by omega
  unfold Spec SumLib.sum
  rw [fold_ones]
  change 2*k*(w+h-2)-8*k*(k-1)=(xs.length:Int)
  rw [hlen]
  unfold encoded
  rw [List.length_map]
  exact (pairs_count w h k hk hw hh).symm

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_lib
