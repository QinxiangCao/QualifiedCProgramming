From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem CommonAssertion StoreAux.
From SimpleC.SL.PredModule Require Import ArrayLib Array2Lib PtrArray2Lib.
Require Export GraphLibCore.
Require Import Logic.LogicGenerator.demo932.Interface.

Local Open Scope Z_scope.
Import ListNotations.
Local Open Scope list.

(**
  Public entry point for the graph memory library.

  [GraphLibCore.v] contains the generic templates.  This file exposes the
  concrete int-matrix instances currently used by DFS/Floyd.  Additional C cell
  types can be recovered by applying [MatrixRowsRepLib], [MatrixPtrRowsRepLib],
  or [MatrixLayoutStore] to the corresponding [ELEMENT_CELL].
*)

Module Type GraphLibSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (CRules: SeparationLogicSig)
  (DePredSig : DerivedPredSig ArchImpl Endian CRules)
  (SLibSig : StoreLibSig ArchImpl Endian CRules DePredSig)
  (ALibSig : ArrayLibSig ArchImpl Endian CRules DePredSig SLibSig)
  (A2LibSig : Array2LibSig ArchImpl Endian CRules DePredSig SLibSig ALibSig)
  (P2LibSig : PtrArray2LibSig ArchImpl Endian CRules DePredSig SLibSig ALibSig).

Include GraphLibCoreSig
  ArchImpl Endian CRules DePredSig SLibSig ALibSig A2LibSig P2LibSig.

Import ALibSig.

Module IntMatrixLayoutStore := MatrixLayoutStore (StoreIntAsElement).
Module IntMatrixRowsRep := MatrixRowsRepLib (StoreIntAsElement).
Module IntPtrMatrixRowsRep := MatrixPtrRowsRepLib (StoreIntAsElement).

Module BooleanIntMatrixGraphModelLib (BG : BOOLEAN_MATRIX_GRAPH) :=
  BooleanMatrixGraphModelLib IntMatrixLayoutStore BG.

End GraphLibSig.
