import GraphLib.directed.rootedtree

namespace GraphLib.directed.dfstree
open GraphLib.directed.rootedtree
universe u v w
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]

def dfn_valid (dfstree : G) (dfn : V -> Nat) : Prop :=
  ∀ (x y : V), step dfstree x y -> dfn x < dfn y

variable {dfstree : G} {dfn : V -> Nat} {dfnv : dfn_valid dfstree dfn}
include dfnv

theorem dfn_valid_offspring (x y : V) (h : offspring dfstree x y) : dfn x ≤ dfn y := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact Nat.le_refl _
  | hstep x a y hs _ ih => have := dfnv x a hs; omega

theorem dfn_valid_offspring' (x y : V) (hn : x ≠ y) (h : offspring dfstree x y) : dfn x < dfn y := by
  rcases reachable_1n x y h with ⟨a, hs, hr⟩ | he
  · have := dfnv x a hs
    have := dfn_valid_offspring (dfnv := dfnv) a y hr
    omega
  · exact (hn he).elim

theorem offspring_reachable_gt (x y : V) (h : offspring dfstree x y) :
    reachable_dfn_gt dfn (dfn x) dfstree x y := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact ⟨0, rfl⟩
  | hstep x a y hs _ ih =>
    have hm := Nat.le_of_lt (dfnv x a hs)
    exact clos_refl_trans_cons ⟨hs, hm⟩ (reachable_gt_mono dfstree (dfn a) (dfn x) a y hm ih)

end GraphLib.directed.dfstree
