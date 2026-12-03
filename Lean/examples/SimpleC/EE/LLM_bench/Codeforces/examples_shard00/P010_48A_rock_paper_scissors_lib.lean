import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib
set_option maxHeartbeats 200000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib
open AUXLib
open SimpleC.EE.LLM_bench.Codeforces.Array2

def rock : List Int := [114,111,99,107]
def paper : List Int := [112,97,112,101,114]
def scissors : List Int := [115,99,105,115,115,111,114,115]
def Gesture (g : List Int) : Prop := g=rock ∨ g=paper ∨ g=scissors
def Beats (x y : List Int) : Prop := (x=rock ∧ y=scissors) ∨ (x=scissors ∧ y=paper) ∨ (x=paper ∧ y=rock)
def Pre (f m s : List Int) : Prop := Gesture f ∧ Gesture m ∧ Gesture s
def Spec (f m s out : List Int) : Prop :=
  (out=[70] ∧ Beats f m ∧ Beats f s) ∨ (out=[77] ∧ Beats m f ∧ Beats m s) ∨
  (out=[83] ∧ Beats s f ∧ Beats s m) ∨
  (out=[63] ∧ ¬(Beats f m ∧ Beats f s) ∧ ¬(Beats m f ∧ Beats m s) ∧ ¬(Beats s f ∧ Beats s m))

theorem gesture_at (players : List (List Int)) (i : Int) (hi : 0≤i ∧ i<3)
    (hp : Pre (Znth 0 players []) (Znth 1 players []) (Znth 2 players [])) : Gesture (Znth i players []) := by
  have he : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases he with rfl|rfl|rfl
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2

theorem gesture_head (g : List Int) (hg : Gesture g) : Znth 0 g 0=114 ∨ Znth 0 g 0=112 ∨ Znth 0 g 0=115 := by
  rcases hg with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem gesture_of_head_rock (g : List Int) (hg : Gesture g) (hh : Znth 0 g 0=114) : g=rock := by
  rcases hg with rfl|rfl|rfl
  · rfl
  · change (112:Int)=114 at hh;omega
  · change (115:Int)=114 at hh;omega

theorem gesture_of_head_paper (g : List Int) (hg : Gesture g) (hh : Znth 0 g 0=112) : g=paper := by
  rcases hg with rfl|rfl|rfl
  · change (114:Int)=112 at hh;omega
  · rfl
  · change (115:Int)=112 at hh;omega

theorem gesture_of_head_scissors (g : List Int) (hg : Gesture g) (hh : Znth 0 g 0=115) : g=scissors := by
  rcases hg with rfl|rfl|rfl
  · change (114:Int)=115 at hh;omega
  · change (112:Int)=115 at hh;omega
  · rfl

theorem beats_heads (x y : List Int) (h : Beats x y) :
    (Znth 0 x 0=114 ∧ Znth 0 y 0=115) ∨ (Znth 0 x 0=115 ∧ Znth 0 y 0=112) ∨ (Znth 0 x 0=112 ∧ Znth 0 y 0=114) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)

theorem mixed_read_restore (mem : List (List (Option Int))) (i v : Int) (d : List (Option Int))
    (hi : 0≤i ∧ i<Zlength mem) (hc : Znth 0 (Znth i mem []) none=some v) :
    mixed_val (Znth i mem d) 0=v ∧
    replace_mixed_row i (replace_Znth 0 (some (mixed_val (Znth i mem d) 0)) (Znth i mem d)) mem=mem := by
  rw [Znth_indep mem i d [] hi]
  have hv : mixed_val (Znth i mem []) 0=v := by unfold mixed_val;rw [hc];rfl
  refine ⟨hv,?_⟩
  rw [hv,←hc,replace_Znth_Znth]
  unfold replace_mixed_row
  exact replace_Znth_Znth _ _ _
end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib
