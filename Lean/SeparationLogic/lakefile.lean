import Lake

open Lake DSL

package «separationlogic» where

require auxlibs from "../auxlibs"
require compcert from "../compcert_lib"
require flocq from "../flocq"
require unifysl from "../unifysl"
require setsclass from "../sets"
require monadlib from "../MonadLib"

@[default_target]
lean_lib SeparationLogic where
  roots := #[`SimpleC.SL, `SimpleC.Common.CTypes, `SimpleC.CoreLang.CTypes, `SimpleC.Common.COps, `SimpleC.CSE.CStateDef, `SimpleC.CSE.CExprValHelper,
    `SimpleC.ASRT.PolyExpr_eq_rect, `SimpleC.ASRT.ExprDef, `SimpleC.ASRT.LocalDef, `SimpleC.ASRT.AsrtDefAux,
    `SimpleC.ASRT.PropDef, `SimpleC.ASRT.SepDef, `SimpleC.ASRT.AsrtDef,
    `SimpleC.CSE.AsrtDenote, `SimpleC.CSE.SoundLemma,
    `SimpleC.Verification.StrategyPrelude, `SimpleC.Verification.VCPrelude, `SimpleC.Verification.SafeExecPrelude]

@[default_target]
lean_lib SeparationLogicTests where
  roots := #[`NewSourceMemoryTests, `VerificationPreludeTests, `SeparationLogicTests, `IntLibTests, `IntLibTacticTests, `FloatLibTests, `FloatLibSourceTests, `CArchTests,
    `CNotationApiTests, `CoqBoolUpdateTests, `UnifyslBridgeTests, `CommonAssertionBinderFixture,
    `CommonAssertionTests, `CommonAssertionArchTests, `FloatVCGoalTests, `FloatVCProofTests, `FloatStoreBackendTests,
    `AssertionTests, `FunAssertionTests, `ConAssertionTests, `StoreAuxTests, `ArrayLibCoreTests,
    `ArrayLibTests, `ArrayTailRegressionTests, `ArrayLiteralRegressionTests, `Array2LibCoreTests, `Array2LibTests, `Array3LibCoreTests,
    `Array3LibTests, `ArrayArchitectureTests, `MapLibTests,
    `PtrArray2LibCoreTests, `PtrArray2LibTests, `StringLibTests,
    `HeapGraphContracts, `CSESoundContracts, `CriticalSTSTests, `SeparationLogicApiTests, `SeparationLogicAggregateTests,
    `NestedCriticalSTSTests, `LeanPrinterApiTests,
    `AutomationProbe]
