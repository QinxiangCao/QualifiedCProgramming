import Lake

open Lake DSL

package «auxlibs» where

require compcert from "../compcert_lib"

@[default_target]
lean_lib AUXLib where
  -- Other packages also own AUXLib modules (Relations, ListSets and SetsFastTac).
  roots := #[]
  globs := #[
    .one `AUXLib, .one `AUXLib.Arithmetic, .one `AUXLib.Axioms,
    .andSubmodules `AUXLib.BinaryTree, .one `AUXLib.Bool, .one `AUXLib.CoqList,
    .one `AUXLib.BinaryTreeOrderedInsert, .one `AUXLib.BinaryTreeOrderedDelete,
    .one `AUXLib.BinaryTreePaths, .one `AUXLib.BinaryTreePredecessor,
    .one `AUXLib.BinaryTreePredecessorSetFacts, .one `AUXLib.BinaryTreePredecessorValueFacts,
    .one `AUXLib.Decision, .one `AUXLib.Defaults, .one `AUXLib.EqDec, .one `AUXLib.Feq,
    .one `AUXLib.Idents, .one `AUXLib.IntAuto, .one `AUXLib.ListDec,
    .andSubmodules `AUXLib.ListLib, .one `AUXLib.MonotonicList, .one `AUXLib.Morphisms,
    .one `AUXLib.MorphismsProp, .one `AUXLib.NiaCompat, .one `AUXLib.NumberTheory,
    .one `AUXLib.Option, .andSubmodules `AUXLib.OrdersDecFact, .one `AUXLib.Prime,
    .one `AUXLib.ProjNotations, .one `AUXLib.RelPrime, .one `AUXLib.SetoidRewrite,
    .one `AUXLib.Sorting, .one `AUXLib.Tactics, .one `AUXLib.Vec,
    .one `AUXLib.VMap, .one `AUXLib.ZParity, .submodules `AUXLib.Compatibility
  ]

@[default_target]
lean_lib AUXLibSetoidRewriteTests where
  roots := #[`AUXLibSetoidRewriteTests]

@[default_target]
lean_lib AUXLibListLibTests where
  roots := #[`AUXLibListLibTests]

@[default_target]
lean_lib AUXLibIntAutoTests where
  roots := #[`AUXLibIntAutoTests]

@[default_target]
lean_lib AUXLibNiaCompatTests where
  roots := #[`AUXLibNiaCompatTests]

@[default_target]
lean_lib AUXLibIdentsVMapTests where
  roots := #[`AUXLibIdentsVMapTests]

@[default_target]
lean_lib AUXLibOrdersDecFactTests where
  roots := #[`AUXLibOrdersDecFactTests]

@[default_target]
lean_lib AUXLibBinaryTreeTests where
  roots := #[`AUXLibBinaryTreeTests, `AUXLibBinaryTreeKeyAPI,
    `AUXLibBinaryTreeKeyTests, `AUXLibBinaryTreeKeyContracts, `AUXLibBinaryTreeKeyReviewTests,
    `AUXLibBinaryTreeMapContracts, `AUXLibBinaryTreeMapTests, `AUXLibBinaryTreeAuditTests,
    `AUXLibBinaryTreeLookupContracts, `AUXLibBinaryTreeLookupTests,
    `AUXLibBinaryTreeInsertContracts, `AUXLibBinaryTreeInsertTests,
    `AUXLibBinaryTreeDeleteContracts, `AUXLibBinaryTreeDeleteTests,
    `AUXLibBinaryTreeAutomationTests]

@[default_target]
lean_lib AUXLibRemainingTests where
  roots := #[`AUXLibListDecTests, `AUXLibProjectionTests, `AUXLibCompletionAPI, `AUXLibCompletionContracts,
    `AUXLibRemainingTests, `AUXLibBinaryTreeInterfaceTests, `AUXLibVecReviewTests]
@[default_target]
lean_lib AUXLibOrderedBinaryTreeTests where
  roots := #[`BinaryTreeOrderedInsertTests, `BinaryTreeOrderedDeleteTests, `BinaryTreePathsTests,
    `BinaryTreePredecessorTests, `BinaryTreePredecessorSetFactsTests,
    `BinaryTreePredecessorValueFactsTests]
