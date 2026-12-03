import SimpleC.SL.LeanPrinterPrelude
import AUXLib.ZParity
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_lib
open AUXLib

def Grid3 (g : List (List Int)) : Prop := Zlength g=3 ∧ Forall (fun row=>Zlength row=3) g
def cell (g : List (List Int)) (i j : Int) : Int := if 0≤i ∧ 0≤j then Znth j (Znth i g []) 0 else 0
def toggles (g : List (List Int)) (i j : Int) : Int := cell g i j+cell g (i-1) j+cell g (i+1) j+cell g i (j-1)+cell g i (j+1)
def Pre (_g : List (List Int)) : Prop := True
def Spec (g out : List (List Int)) : Prop := Grid3 out ∧ ∀ i j,0≤i ∧ i<3 → 0≤j ∧ j<3 → cell out i j=if Z.even (toggles g i j) then 1 else 0
def lights_di : List Int := [0,-1,1,0,0]
def lights_dj : List Int := [0,0,0,-1,1]
def OutputPrefix (g out : List (List Int)) (k : Int) : Prop := Grid3 out ∧ ∀ i j,0≤i ∧ i<3 → 0≤j ∧ j<3 → 3*i+j<k → cell out i j=if Z.even (toggles g i j) then 1 else 0
def TogglePrefix (g : List (List Int)) (i j d tog : Int) : Prop :=
  (d=0 ∧ tog=0) ∨ (d=1 ∧ tog=cell g i j) ∨
  (d=2 ∧ tog=cell g i j+cell g (i-1) j) ∨
  (d=3 ∧ tog=cell g i j+cell g (i-1) j+cell g (i+1) j) ∨
  (d=4 ∧ tog=cell g i j+cell g (i-1) j+cell g (i+1) j+cell g i (j-1)) ∨
  (d=5 ∧ tog=toggles g i j)
def output_bit (g : List (List Int)) (i j : Int) : Int := if Z.even (toggles g i j) then 1 else 0
def staged_output_cell (g : List (List Int)) (i j k : Int) : Option Int := if 3*i+j<k then some (output_bit g i j) else none
def staged_output_row (g : List (List Int)) (i k : Int) : List (Option Int) := [staged_output_cell g i 0 k,staged_output_cell g i 1 k,staged_output_cell g i 2 k]
def staged_output (g : List (List Int)) (k : Int) : List (List (Option Int)) := [staged_output_row g 0 k,staged_output_row g 1 k,staged_output_row g 2 k]
def out_grid (g : List (List Int)) : List (List Int) :=
  [[output_bit g 0 0,output_bit g 0 1,output_bit g 0 2],
   [output_bit g 1 0,output_bit g 1 1,output_bit g 1 2],
   [output_bit g 2 0,output_bit g 2 1,output_bit g 2 2]]

theorem toggle_step (g : List (List Int)) (i j d tog : Int) (hd : 0≤d ∧ d<5) (ht : TogglePrefix g i j d tog) :
    TogglePrefix g i j (d+1) (tog+cell g (i+Znth d lights_di 0) (j+Znth d lights_dj 0)) := by
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨he,_⟩
  · right;left
    change (0:Int)+1=1 ∧ 0+cell g (i+0) (j+0)=cell g i j
    exact ⟨rfl,by simp only [Int.add_zero,Int.zero_add]⟩
  · right;right;left
    change (1:Int)+1=2 ∧ cell g i j+cell g (i+(-1)) (j+0)=cell g i j+cell g (i-1) j
    exact ⟨rfl,by simp only [Int.add_zero,sub_eq_add_neg]⟩
  · right;right;right;left
    change (2:Int)+1=3 ∧ (cell g i j+cell g (i-1) j)+cell g (i+1) (j+0)=_
    exact ⟨rfl,by simp only [Int.add_zero]⟩
  · right;right;right;right;left
    change (3:Int)+1=4 ∧ (cell g i j+cell g (i-1) j+cell g (i+1) j)+cell g (i+0) (j+(-1))=_
    exact ⟨rfl,by simp only [Int.add_zero,sub_eq_add_neg]⟩
  · right;right;right;right;right
    change (4:Int)+1=5 ∧ (cell g i j+cell g (i-1) j+cell g (i+1) j+cell g i (j-1))+cell g (i+0) (j+1)=_
    exact ⟨rfl,by simp only [Int.add_zero];rfl⟩
  · omega

theorem nth_overflow {A : Type} (xs : List A) (i : Int) (d : A) (hi : Zlength xs≤i) : Znth i xs d=d := by
  have hn : xs.length≤i.toNat := by change (xs.length:Int)≤i at hi;omega
  change xs[i.toNat]?.getD d=d
  rw [List.getElem?_eq_none hn]
  rfl

theorem cell_in_bounds (g : List (List Int)) (d : List Int) (i j : Int)
    (hl : Zlength g=3) (hi : 0≤i ∧ i<3) (hj : 0≤j ∧ j<3) : cell g i j=Znth j (Znth i g d) 0 := by
  unfold cell
  rw [if_pos ⟨hi.1,hj.1⟩,Znth_indep g i [] d (by omega)]

theorem cell_outside (g : List (List Int)) (d : List Int) (i j : Int)
    (hl : Zlength g=3) (hr : ∀ r,0≤r ∧ r<3 → Zlength (Znth r g d)=3)
    (hout : i<0 ∨ 3≤i ∨ j<0 ∨ 3≤j) : cell g i j=0 := by
  unfold cell
  split
  · rename_i h
    by_cases hi : i<3
    · rw [Znth_indep g i [] d (by omega)]
      exact nth_overflow _ j 0 (by have := hr i ⟨h.1,hi⟩;omega)
    · rw [nth_overflow g i [] (by omega)]
      exact nth_overflow [] j 0 (by change (0:Int)≤j;omega)
  · rfl

theorem cell_bounds (g : List (List Int)) (d : List Int) (i j : Int)
    (hl : Zlength g=3) (hr : ∀ r,0≤r ∧ r<3 → Zlength (Znth r g d)=3)
    (hc : ∀ r c,((0≤r ∧ r<3) ∧ 0≤c) ∧ c<3 → 0≤Znth c (Znth r g d) 0 ∧ Znth c (Znth r g d) 0≤100) :
    0≤cell g i j ∧ cell g i j≤100 := by
  by_cases hi : 0≤i ∧ i<3
  · by_cases hj : 0≤j ∧ j<3
    · rw [cell_in_bounds g d i j hl hi hj];exact hc i j (by omega)
    · rw [cell_outside g d i j hl hr (by omega)];omega
  · rw [cell_outside g d i j hl hr (by omega)];omega

theorem toggle_bounds (g : List (List Int)) (i j d tog : Int)
    (hc : ∀ r c,0≤cell g r c ∧ cell g r c≤100) (ht : TogglePrefix g i j d tog) : 0≤tog ∧ tog≤500 := by
  have h0:=hc i j;have h1:=hc (i-1) j;have h2:=hc (i+1) j;have h3:=hc i (j-1);have h4:=hc i (j+1)
  unfold TogglePrefix toggles at ht
  rcases ht with h|h|h|h|h|h <;> omega

theorem toggle_skip (g : List (List Int)) (i j d tog : Int) (hd : 0≤d ∧ d<5) (ht : TogglePrefix g i j d tog)
    (hz : cell g (i+Znth d lights_di 0) (j+Znth d lights_dj 0)=0) : TogglePrefix g i j (d+1) tog := by
  have h:=toggle_step g i j d tog hd ht
  rw [hz,Int.add_zero] at h
  exact h

theorem toggle_finish (g : List (List Int)) (i j tog : Int) (ht : TogglePrefix g i j 5 tog) : tog=toggles g i j := by
  rcases ht with h|h|h|h|h|h <;> omega

theorem output_bit_zero_rem (g : List (List Int)) (i j tog : Int) (hn : 0≤tog)
    (ht : tog=toggles g i j) (hz : Z.rem tog 2=0) : output_bit g i j=1 := by
  have he : tog%2=0 := by rw [Z.rem,Int.tmod_eq_emod_of_nonneg hn] at hz;exact hz
  unfold output_bit Z.even
  rw [←ht,he]
  rfl

theorem output_bit_nonzero_rem (g : List (List Int)) (i j tog : Int) (hn : 0≤tog)
    (ht : tog=toggles g i j) (hz : Z.rem tog 2≠0) : output_bit g i j=0 := by
  have he : tog%2≠0 := by rw [Z.rem,Int.tmod_eq_emod_of_nonneg hn] at hz;exact hz
  unfold output_bit Z.even
  rw [←ht]
  simp only [he,decide_false,Bool.false_eq_true,↓reduceIte]

theorem staged_initial (g : List (List Int)) : staged_output g 0=List.replicate 3 (List.replicate 3 (none : Option Int)) := by rfl
theorem staged_final (g : List (List Int)) : staged_output g 9=(out_grid g).map (List.map Option.some) := by rfl
theorem staged_step (g : List (List Int)) (i j : Int) (hi : 0≤i ∧ i<3) (hj : 0≤j ∧ j<3) :
    replace_Znth i (replace_Znth j (some (output_bit g i j)) (Znth i (staged_output g (3*i+j)) []))
      (staged_output g (3*i+j))=staged_output g (3*i+j+1) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> rfl
theorem final_spec (g : List (List Int)) : Spec g (out_grid g) := by
  constructor
  · exact ⟨rfl,Forall.cons rfl (Forall.cons rfl (Forall.cons rfl Forall.nil))⟩
  · intro i j hi hj
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> rfl

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_lib
