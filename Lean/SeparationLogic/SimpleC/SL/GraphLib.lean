import SimpleC.SL.GraphLibCore

namespace SimpleC.SL.GraphLib

open SimpleC.SL.CommonAssertion SimpleC.SL.CArch SimpleC.SL.StoreAux SimpleC.SL.ArrayLib
open SimpleC.SL.Array2Lib SimpleC.SL.PtrArray2Lib SimpleC.SL.GraphLibCore

structure GraphLibSig (Arch : CArchSig) (Endian : CEndianSig) (C : SeparationLogicSig)
    (D : DerivedPredSig Arch Endian C) (S : StoreLibSig Arch Endian C D)
    (A : ArrayLibSig Arch Endian C D S) (A₂ : Array2LibSig Arch Endian C D S A)
    (P₂ : PtrArray2LibSig Arch Endian C D S A)
    extends GraphLibCoreSig Arch Endian C D S A A₂ P₂

namespace GraphLibSig
export GraphLibCoreSig (vertex_index matrix_cell matrix_shape matrix_layout mkMatrixLayout
  matrix_size matrix_rows MATRIX_LAYOUT_STORE MatrixLayoutStore MatrixRowsRepLib MatrixPtrRowsRepLib
  MATRIX_GRAPH_VIEW MatrixGraphModelLib bit_cell BOOLEAN_MATRIX_GRAPH BooleanMatrixGraphView
  BooleanMatrixGraphModelLib)

variable (Arch : CArchSig) (Endian : CEndianSig) (C : SeparationLogicSig)
  (D : DerivedPredSig Arch Endian C) (S : StoreLibSig Arch Endian C D)

noncomputable abbrev IntMatrixLayoutStore := MatrixLayoutStore (ArrayLibSig.StoreIntAsElement Arch Endian C D S)

noncomputable abbrev IntMatrixRowsRep := MatrixRowsRepLib (ArrayLibSig.StoreIntAsElement Arch Endian C D S)

noncomputable abbrev IntPtrMatrixRowsRep := MatrixPtrRowsRepLib (ArrayLibSig.StoreIntAsElement Arch Endian C D S)

noncomputable abbrev BooleanIntMatrixGraphModelLib (BG : BOOLEAN_MATRIX_GRAPH) :=
  BooleanMatrixGraphModelLib (IntMatrixLayoutStore Arch Endian C D S).toMATRIX_LAYOUT_STORE BG

end GraphLibSig
end SimpleC.SL.GraphLib
