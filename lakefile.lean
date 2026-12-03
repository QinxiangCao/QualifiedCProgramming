import Lake

open Lake DSL

package qcp_binary_democases where

require separationlogic from "./Lean/SeparationLogic"
require auxlibs from "./Lean/auxlibs"
require compcert from "./Lean/compcert_lib"
require unifysl from "./Lean/unifysl"
require setsclass from "./Lean/sets"
require fixedpoints from "./Lean/fixedpoints"
require monadlib from "./Lean/MonadLib"
require listlib from "./Lean/listlib"
require maxminlib from "./Lean/maxminlib"
require sumlib from "./Lean/sumlib"
require graphlib from "./Lean/graphlib"

lean_lib QCPSharedModels where
  roots := #[`SimpleC.EE.sll_merge_rel_lib, `SimpleC.EE.kmp_rel_lib]
  srcDir := "Lean/examples"

@[default_target]
lean_lib QCPDemosLLM where
  roots := #[`SimpleC.EE.QCP_demos_LLM]
  globs := #[`SimpleC.EE.QCP_demos_LLM.*]
  srcDir := "Lean/examples"

lean_lib LLMBench where
  roots := #[`SimpleC.EE.LLM_bench]
  globs := #[`SimpleC.EE.LLM_bench.*]
  srcDir := "Lean/examples"

lean_lib QCPDemosTutorial where
  roots := #[`SimpleC.EE.QCP_demos_tutorial]
  globs := #[`SimpleC.EE.QCP_demos_tutorial.*]
  srcDir := "Lean/examples"

lean_lib QCPDemosHuman where
  roots := #[`SimpleC.EE.QCP_demos_human]
  globs := #[`SimpleC.EE.QCP_demos_human.*]
  srcDir := "Lean/examples"

lean_lib TestCodeVerify where
  roots := #[`SimpleC.EE.test_code_verify]
  globs := #[`SimpleC.EE.test_code_verify.*]
  srcDir := "Lean/examples"

lean_lib QCPStdlib where
  roots := #[`SimpleC.stdlib]
  globs := #[`SimpleC.stdlib.*]
  srcDir := "Lean/examples"

lean_lib QCPVerification where
  roots := #[`SimpleC.Verification]
  globs := #[`SimpleC.Verification.*]
  srcDir := "Lean/examples"
