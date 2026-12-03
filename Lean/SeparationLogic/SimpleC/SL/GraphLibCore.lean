import SimpleC.SL.Array2Lib
import SimpleC.SL.PtrArray2Lib

namespace SimpleC.SL.GraphLibCore

open AUXLib SimpleC.SL.CArch SimpleC.SL.CommonAssertion SimpleC.SL.StoreAux
open SimpleC.SL.ArrayLib SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
open SimpleC.SL.Array2Lib SimpleC.SL.PtrArray2Lib

structure GraphLibCoreSig (Arch : CArchSig) (Endian : CEndianSig) (C : SeparationLogicSig)
    (D : DerivedPredSig Arch Endian C) (S : StoreLibSig Arch Endian C D)
    (A : ArrayLibSig Arch Endian C D S) (_ : Array2LibSig Arch Endian C D S A)
    (_ : PtrArray2LibSig Arch Endian C D S A) : Type where

namespace GraphLibCoreSig

def vertex_index (n v : Int) : Prop := 0 ≤ v ∧ v < n

def matrix_cell {A : Type u} (rows : List (List A)) (default : A) (u v : Int) : A :=
  Znth v (Znth u rows []) default

def matrix_shape {A : Type u} (n : Int) (rows : List (List A)) : Prop :=
  Zlength rows = n ∧ ∀ i, vertex_index n i → Zlength (Znth i rows []) = n

structure matrix_layout (A : Type u) where
  mkMatrixLayout ::
  matrix_size : Int
  matrix_rows : List (List A)

export matrix_layout (matrix_size matrix_rows)
@[match_pattern] abbrev mkMatrixLayout (A : Type u) := @matrix_layout.mkMatrixLayout A

structure MATRIX_LAYOUT_STORE (C : SeparationLogicSig) (Cell : Type u) where
  Layout : Type v
  layout_size : Layout → Int
  layout_rows : Layout → List (List Cell)
  layout_rep : Mem.addr → Layout → C.expr

abbrev MATRIX_LAYOUT_STORE.Cell {C : SeparationLogicSig} {T : Type u} (_ : MATRIX_LAYOUT_STORE C T) := T

variable {Arch : CArchSig} {Endian : CEndianSig} {C : SeparationLogicSig}
  {D : DerivedPredSig Arch Endian C} {S : StoreLibSig Arch Endian C D}
  (ES : ELEMENT_STORE Arch Endian C D S)

structure MatrixLayoutModule (ES : ELEMENT_STORE Arch Endian C D S)
    extends MATRIX_LAYOUT_STORE.{0,0} C ES.A

abbrev MatrixLayoutModule.CellArray2 {ES : ELEMENT_STORE Arch Endian C D S} (_ : MatrixLayoutModule ES) :
    Array2LibSig.Array2Facade Arch Endian C D S := ⟨ES⟩

def MatrixLayoutStore : MatrixLayoutModule ES where
  Layout := matrix_layout ES.A
  layout_size := matrix_size
  layout_rows := matrix_rows
  layout_rep matrix layout := (Array2LibCore.Array2LibCoreSig.Array2Lib.full ES) matrix layout.matrix_size
    layout.matrix_size layout.matrix_rows

-- Each functor exposes its underlying array module. The square and pointer
-- layouts use different full predicates, including different shape arguments.

structure MatrixRowsRepLibModule (ES : ELEMENT_STORE Arch Endian C D S) : Type where

abbrev MatrixRowsRepLib : MatrixRowsRepLibModule ES := {}

namespace MatrixRowsRepLibModule
variable {ES} (self : MatrixRowsRepLibModule ES)

abbrev CellArray2 (_self : MatrixRowsRepLibModule ES) : Array2LibSig.Array2Facade Arch Endian C D S := ⟨ES⟩

def matrix_rep (size : Int) (matrix : Mem.addr) (rows : List (List ES.A)) : C.expr :=
  self.CellArray2.full matrix size size rows

def store_graph (size : Int) (model : List (List ES.A) → Prop) (matrix : Mem.addr)
    (rows : List (List ES.A)) : C.expr :=
  C.andp (C.coq_prop (model rows)) (self.matrix_rep size matrix rows)

variable (size : Int) (model : List (List ES.A) → Prop) (matrix : Mem.addr) (rows : List (List ES.A))

theorem store_graph_elim_matrix :
    C.derivable1 (self.store_graph size model matrix rows)
      (C.andp (C.coq_prop (model rows)) (self.matrix_rep size matrix rows)) :=
  C.toContext.derivable1_refl _

theorem store_graph_elim :
    C.derivable1 (self.store_graph size model matrix rows)
      (C.andp (C.coq_prop (model rows)) (self.CellArray2.full matrix size size rows)) :=
  self.store_graph_elim_matrix size model matrix rows

theorem store_graph_model :
    C.derivable1 (self.store_graph size model matrix rows) (C.coq_prop (model rows)) :=
  C.toContext.derivable1_andp_elim1 _ _

theorem store_graph_intro_matrix (h : model rows) :
    C.derivable1 (self.matrix_rep size matrix rows) (self.store_graph size model matrix rows) :=
  C.toContext.derivable1_andp_intros _ _ _ (C.toContext.derivable1s_coq_prop_r _ _ h)
    (C.toContext.derivable1_refl _)

theorem store_graph_intro (h : model rows) :
    C.derivable1 (self.CellArray2.full matrix size size rows) (self.store_graph size model matrix rows) :=
  self.store_graph_intro_matrix size model matrix rows h

end MatrixRowsRepLibModule

structure MatrixPtrRowsRepLibModule (ES : ELEMENT_STORE Arch Endian C D S) : Type where

abbrev MatrixPtrRowsRepLib : MatrixPtrRowsRepLibModule ES := {}

namespace MatrixPtrRowsRepLibModule
variable {ES} (self : MatrixPtrRowsRepLibModule ES)

abbrev CellPtrArray2 (_self : MatrixPtrRowsRepLibModule ES) : PtrArray2LibSig.PtrArray2Facade Arch Endian C D S := ⟨ES⟩

noncomputable def matrix_rep (row_count : Int) (matrix : Mem.addr) (rows : List (List ES.A)) : C.expr :=
  self.CellPtrArray2.full matrix row_count rows

noncomputable def store_graph (row_count : Int) (model : List (List ES.A) → Prop) (matrix : Mem.addr)
    (rows : List (List ES.A)) : C.expr :=
  C.andp (C.coq_prop (model rows)) (self.matrix_rep row_count matrix rows)

variable (row_count : Int) (model : List (List ES.A) → Prop) (matrix : Mem.addr) (rows : List (List ES.A))

theorem store_graph_elim_matrix :
    C.derivable1 (self.store_graph row_count model matrix rows)
      (C.andp (C.coq_prop (model rows)) (self.matrix_rep row_count matrix rows)) :=
  C.toContext.derivable1_refl _

theorem store_graph_elim :
    C.derivable1 (self.store_graph row_count model matrix rows)
      (C.andp (C.coq_prop (model rows)) (self.CellPtrArray2.full matrix row_count rows)) :=
  self.store_graph_elim_matrix row_count model matrix rows

theorem store_graph_model :
    C.derivable1 (self.store_graph row_count model matrix rows) (C.coq_prop (model rows)) :=
  C.toContext.derivable1_andp_elim1 _ _

theorem store_graph_intro_matrix (h : model rows) :
    C.derivable1 (self.matrix_rep row_count matrix rows) (self.store_graph row_count model matrix rows) :=
  C.toContext.derivable1_andp_intros _ _ _ (C.toContext.derivable1s_coq_prop_r _ _ h)
    (C.toContext.derivable1_refl _)

theorem store_graph_intro (h : model rows) :
    C.derivable1 (self.CellPtrArray2.full matrix row_count rows) (self.store_graph row_count model matrix rows) :=
  self.store_graph_intro_matrix row_count model matrix rows h

end MatrixPtrRowsRepLibModule

structure MATRIX_GRAPH_VIEW (Cell : Type u) where
  G : Type v
  View : Type w
  storage_size : G → Int
  graph_wf : G → Prop
  vertex_valid : G → Int → Prop
  cell_default : Cell
  cell_valid : Cell → Prop
  cell_view : Cell → View
  graph_view : G → Int → Int → View
  view_rel : View → View → Prop
  vertex_valid_storage : ∀ g v, graph_wf g → vertex_valid g v → vertex_index (storage_size g) v

abbrev MATRIX_GRAPH_VIEW.Cell {T : Type u} (_ : MATRIX_GRAPH_VIEW T) := T

variable {T : Type u} (MLS : MATRIX_LAYOUT_STORE C T) (view : MATRIX_GRAPH_VIEW T)

structure GraphModelModule (MLS : MATRIX_LAYOUT_STORE C T) (view : MATRIX_GRAPH_VIEW T) : Type where

abbrev MatrixGraphModelLib : GraphModelModule MLS view := {}

namespace GraphModelModule
variable {MLS view} (self : GraphModelModule MLS view)

abbrev G (_self : GraphModelModule MLS view) := view.G
abbrev Layout (_self : GraphModelModule MLS view) := MLS.Layout
abbrev layout_size (_self : GraphModelModule MLS view) := MLS.layout_size
abbrev layout_rows (_self : GraphModelModule MLS view) := MLS.layout_rows

def cell (layout : self.Layout) (u v : Int) : T :=
  matrix_cell (self.layout_rows layout) view.cell_default u v

def cells_valid (_g : self.G) (layout : self.Layout) : Prop :=
  ∀ i j, vertex_index (self.layout_size layout) i → vertex_index (self.layout_size layout) j →
    view.cell_valid (self.cell layout i j)

def model (g : self.G) (layout : self.Layout) : Prop :=
  view.graph_wf g ∧ self.layout_size layout = view.storage_size g ∧
  matrix_shape (self.layout_size layout) (self.layout_rows layout) ∧ self.cells_valid g layout ∧
  ∀ u v, view.vertex_valid g u → view.vertex_valid g v →
    view.view_rel (view.cell_view (self.cell layout u v)) (view.graph_view g u v)

variable (g : self.G) (layout : self.Layout)

theorem model_graph_wf (h : self.model g layout) : view.graph_wf g := h.1

theorem model_size (h : self.model g layout) : MLS.layout_size layout = view.storage_size g := h.2.1

theorem model_shape (h : self.model g layout) : matrix_shape (MLS.layout_size layout) (MLS.layout_rows layout) :=
  h.2.2.1

theorem model_cell_valid (i j : Int) (h : self.model g layout) :
    vertex_index (MLS.layout_size layout) i → vertex_index (MLS.layout_size layout) j →
    view.cell_valid (self.cell layout i j) := h.2.2.2.1 i j

theorem model_view (u v : Int) (h : self.model g layout) :
    view.vertex_valid g u → view.vertex_valid g v →
    view.view_rel (view.cell_view (self.cell layout u v)) (view.graph_view g u v) := h.2.2.2.2 u v

theorem model_active_cell_valid (u v : Int) (h : self.model g layout)
    (hu : view.vertex_valid g u) (hv : view.vertex_valid g v) : view.cell_valid (self.cell layout u v) :=
  self.model_cell_valid g layout u v h
    (by rw [self.model_size g layout h]; exact view.vertex_valid_storage g u h.1 hu)
    (by rw [self.model_size g layout h]; exact view.vertex_valid_storage g v h.1 hv)
end GraphModelModule

def bit_cell (x : Int) : Prop := x = 0 ∨ x = 1

structure BOOLEAN_MATRIX_GRAPH where
  G : Type u
  vertex_count : G → Int
  graph_wf : G → Prop
  vertex_valid : G → Int → Prop
  graph_step : G → Int → Int → Prop
  vertex_valid_count : ∀ g v, graph_wf g → vertex_valid g v → vertex_index (vertex_count g) v

def BooleanMatrixGraphView (BG : BOOLEAN_MATRIX_GRAPH.{v}) : MATRIX_GRAPH_VIEW.{0,v,0} Int where
  G := BG.G
  View := Prop
  storage_size := BG.vertex_count
  graph_wf := BG.graph_wf
  vertex_valid := BG.vertex_valid
  cell_default := 0
  cell_valid := bit_cell
  cell_view x := x = 1
  graph_view := BG.graph_step
  view_rel := Iff
  vertex_valid_storage := BG.vertex_valid_count

structure BooleanModelModule (MLS : MATRIX_LAYOUT_STORE C Int) (BG : BOOLEAN_MATRIX_GRAPH)
    extends GraphModelModule MLS (BooleanMatrixGraphView BG)

abbrev BooleanMatrixGraphModelLib (MLS : MATRIX_LAYOUT_STORE C Int) (BG : BOOLEAN_MATRIX_GRAPH) :
    BooleanModelModule MLS BG := ⟨MatrixGraphModelLib MLS (BooleanMatrixGraphView BG)⟩

namespace BooleanModelModule
variable {MLS : MATRIX_LAYOUT_STORE C Int} {BG : BOOLEAN_MATRIX_GRAPH} (self : BooleanModelModule MLS BG)

abbrev MGV (_self : BooleanModelModule MLS BG) := BooleanMatrixGraphView BG
abbrev MCore := self.toGraphModelModule
abbrev boolean_model := self.model

theorem model_step (g : BG.G) (layout : MLS.Layout) (u v : Int) (h : self.model g layout)
    (hu : BG.vertex_valid g u) (hv : BG.vertex_valid g v) :
    self.cell layout u v = 1 ↔ BG.graph_step g u v := self.model_view g layout u v h hu hv

theorem model_bit_cell (g : BG.G) (layout : MLS.Layout) (u v : Int) (h : self.model g layout)
    (hu : BG.vertex_valid g u) (hv : BG.vertex_valid g v) : bit_cell (self.cell layout u v) :=
  self.model_active_cell_valid g layout u v h hu hv

end BooleanModelModule
end GraphLibCoreSig
end SimpleC.SL.GraphLibCore
