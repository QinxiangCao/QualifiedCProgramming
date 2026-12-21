import SimpleC.SL.StoreAux

namespace SimpleC.SL.ArrayLibCore

open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CArch
open SimpleC.SL.Mem
open SimpleC.SL.StoreAux
open Unifysl.LogicGenerator.demo932

structure ArrayLibCoreSig
    (_Arch : CArchSig)
    (_Endian : CEndianSig)
    (_CRules : SeparationLogicSig)
    (_DePredSig : DerivedPredSig _Arch _Endian _CRules)
    (_SLibSig : StoreAux.StoreLibSig _Arch _Endian _CRules _DePredSig) : Type where

namespace ArrayLibCoreSig

def canonical (Arch : CArchSig) (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (SLibSig : StoreAux.StoreLibSig Arch Endian CRules DePredSig) :
    ArrayLibCoreSig Arch Endian CRules DePredSig SLibSig := {}

structure ELEMENT_CELL
    (Arch : CArchSig)
    (Endian : CEndianSig)
    (CRules : SeparationLogicSig)
    (DePredSig : DerivedPredSig Arch Endian CRules)
    (_SLibSig : StoreAux.StoreLibSig Arch Endian CRules DePredSig) : Type 1 where
  A : Type
  sizeA : Int
  cell : addr -> A -> CRules.expr
  undef_cell : addr -> CRules.expr
  cell_to_undef : forall p a,
    CRules.derivable1 (cell p a) (undef_cell p)
  cell_to_align : forall p a,
    CRules.derivable1 (cell p a) (store_align_n Arch CRules sizeA)
  undef_cell_to_align : forall p,
    CRules.derivable1 (undef_cell p) (store_align_n Arch CRules sizeA)

end ArrayLibCoreSig

end SimpleC.SL.ArrayLibCore
