import SimpleC.SL.GraphLib
import SimpleC.SL.MemDom
import SimpleC.SL.RCMap

namespace HeapGraphContracts
open SimpleC.SL SimpleC.SL.Mem
open SimpleC.SL.MemDom
open scoped SetsNotation

example : ZInterval.Ico_dec (-1) 2 2 = .right (fun h => (Int.lt_irrefl 2) h.2) := rfl
example : ZInterval.Ico_dec (-1) 2 (-1) = .left ⟨by decide, by decide⟩ := rfl
example : mem_pred_dom mem_empty Sets.empty := by
  intro m h p
  change (m p ≠ Noperm) ↔ False
  simp [h p]

example (m₁ m₂ m : mem) (hj : mem_join m₁ m₂ m) (p : addr) (hp : mem_dom m₁ p) :
    m₂ p = Noperm := (notin_mem_dom ..).mp fun h => (mem_join_dom_disjoint _ _ _ hj p).mp ⟨hp, h⟩

namespace Ledger
open SimpleC.SL.RCMap
abbrev M := RCMap.t Unit
private def base : M := RCMap.make (fun _ => none) (fun _ => 0) (fun _ => 2) (fun _ => 0)
private def children (_ : Unit) : List addr := [7, 7]

example : (RCMap.delete children base 3 ()).roots 7 = 2 := rfl
example : (RCMap.delete children base 3 ()).reserved 7 = 2 := rfl
example : (RCMap.delete children base 3 ()).counts 7 = 2 := rfl
example : RCMap.incoming children [(3, ())] 7 = 2 := rfl
example : RCMap.retain base 0 = base := rfl

private def lastRef : M :=
  { base with nodes := fun p => if p = 3 then some () else none, counts := fun _ => 1 }

example (W : List addr × M → RCProgram M) :
    RCMap.release_rec children W ([3, 4], lastRef) =
      W ([7, 7, 4], RCMap.delete children lastRef 3 ()) := rfl

example : rc_errors (RCMap.retain_program { base with counts := fun _ => 2147483647 } 7) := by
  left
  change ¬ ((7 : Int) = 0 ∨ (2147483647 : Int) < 2147483647)
  decide
example {P : RC_PAYLOAD_SIG} (I : RCMAP_SIG P) (m : I.state) (p : addr) :
    I.preserves m (I.retain m p) := RCMapFacts.retain_preserves I m p
example (m : RCMap.t (Type u)) (p : addr) : RCMap.preserves m (RCMap.retain m p) :=
  RCMap.retain_preserves m p

#print axioms RCMap.retain_valid
#print axioms RCMap.release_nrm_unfold
end Ledger

namespace Matrix
open SimpleC.SL.GraphLib.GraphLibSig
open SimpleC.SL.CommonAssertion SimpleC.SL.CArch SimpleC.SL.StoreAux

example : matrix_cell [[1,2],[3,4]] 9 (-1) 0 = 1 := rfl
example : matrix_cell [[1,2],[3,4]] 9 5 2 = 9 := rfl
example : matrix_cell [[1,2],[3,4]] 0 1 0 = 3 := rfl
example (A : Type u) (x : A) : (mkMatrixLayout A 1 [[x]]).matrix_rows = [[x]] := rfl
example (m : matrix_layout (Type u)) : Int := match m with | mkMatrixLayout _ n _ => n

variable (a : CArchSig) (e : CEndianSig) (c : SeparationLogicSig)
  (d : DerivedPredSig a e c) (s : StoreLibSig a e c d)

example (p n : Int) (rs : List (List Int)) :
    (IntMatrixRowsRep a e c d s).matrix_rep n p rs =
      (IntMatrixRowsRep a e c d s).CellArray2.full p n n rs := rfl
example (p n : Int) (rs : List (List Int)) :
    (IntPtrMatrixRowsRep a e c d s).matrix_rep n p rs =
      (IntPtrMatrixRowsRep a e c d s).CellPtrArray2.full p n rs := rfl
example (p : Int) (m : matrix_layout Int) :
    (IntMatrixLayoutStore a e c d s).layout_rep p m =
      (IntMatrixLayoutStore a e c d s).CellArray2.full p m.matrix_size m.matrix_size m.matrix_rows := rfl

example (b : BOOLEAN_MATRIX_GRAPH.{u}) (g : b.G) (m : matrix_layout Int) (i j : Int)
    (h : (BooleanIntMatrixGraphModelLib a e c d s b).model g m)
    (hi : b.vertex_valid g i) (hj : b.vertex_valid g j) :
    matrix_cell m.matrix_rows 0 i j = 1 ↔ b.graph_step g i j :=
  (BooleanIntMatrixGraphModelLib a e c d s b).model_step g m i j h hi hj

#print axioms GraphLibCore.GraphLibCoreSig.GraphModelModule.model_active_cell_valid
end Matrix
end HeapGraphContracts
