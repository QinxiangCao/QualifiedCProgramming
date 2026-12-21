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
    `SimpleC.Verification.StrategyPrelude, `SimpleC.Verification.VCPrelude, `SimpleC.Verification.SafeExecPrelude,
    `SimpleC.SL.LeanPrinterPrelude]

@[default_target]
lean_lib SeparationLogicTests where
  -- The printer-facing compatibility surface is tested with the current CEnv/array API.
  roots := #[`SeparationLogicTests, `IntLibTests, `IntLibTacticTests, `FloatLibTests, `CArchTests, `CNotationApiTests, `UnifyslBridgeTests, `CommonAssertionBinderFixture, `CommonAssertionTests, `IndexedArrayTests, `CommonAssertionArchTests, `FloatVCGoalTests, `FloatVCProofTests, `AssertionTests, `ConAssertionTests, `StoreAuxTests, `StoreAlignChunksTests, `ArrayLibCoreTests, `ArrayLibTests, `ArrayNotationTests, `ArrayHeadNotationTests, `ArrayByteBridgeTests, `ScalarByteBridgeTests, `ArrayUndefByteBridgeTests, `ByteBridgeIntegrationTests, `PredRulesSigTests, `GenericSllPredTests, `GenericDllPredTests, `SllCellTests, `DllCellTests, `SllPred32Tests, `BstKeyValueTests, `BstNodeStoreTests, `BstOrderedIntegrationTests, `BstPureTests, `BstPureContractTests, `BstMemoryTests, `BstPredTests, `BstFactsTests, `Array2LibCoreTests, `Array2LibTests, `Array3LibCoreTests, `FloatLibSourceTests, `CoqBoolUpdateTests, `FloatStoreBackendTests, `FunAssertionTests, `ArrayTailRegressionTests, `ArrayLiteralRegressionTests,
    `Array3LibTests, `ArrayArchitectureTests, `MapLibTests,
    `PtrArray2LibCoreTests, `PtrArray2LibTests, `StringLibTests,
    `HeapGraphContracts, `CSESoundContracts, `CriticalSTSTests, `SeparationLogicApiTests, `SeparationLogicAggregateTests,
    `NestedCriticalSTSTests,
    `AutomationProbe, `NewSourceMemoryTests, `VerificationPreludeTests,
    `InitializedByteBridgeTests, `UnionMergePointerTests, `EndianBindingTests, `LeanPrinterApiTests,
    `ArrayPublicCellContracts, `DefaultsPriorityFixture]
