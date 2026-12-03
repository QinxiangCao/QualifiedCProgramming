import Lake

open Lake DSL

package «setsclass» where

require auxlibs from "../auxlibs"

@[default_target]
lean_lib SetsClass where

@[default_target]
lean_lib SetsClassTests where
  roots := #[`SetsClassTests, `BinaryTreeKeyInteropTests, `BinaryTreeMapInteropTests,
    `BinaryTreeDeleteInteropTests, `UnionProperTests]

@[default_target]
lean_lib P13Tests where
  roots := #[`P13Tests]

@[default_target]
lean_lib ClosureTests

@[default_target]
lean_lib UniverseTests

@[default_target]
lean_lib AbstractRelsTests

@[default_target]
lean_lib InductionTests
