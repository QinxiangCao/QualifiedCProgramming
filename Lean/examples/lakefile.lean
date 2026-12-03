import Lake

open Lake DSL

package qcp_demos_llm_examples where

require separationlogic from "../SeparationLogic"
require auxlibs from "../auxlibs"
require compcert from "../compcert_lib"
require unifysl from "../unifysl"
require setsclass from "../sets"
require fixedpoints from "../fixedpoints"
require monadlib from "../MonadLib"
require listlib from "../listlib"
require maxminlib from "../maxminlib"
require graphlib from "../graphlib"
require sumlib from "../sumlib"

@[default_target]
lean_lib QCPDemosLLM where
  roots := #[`SimpleC.EE.QCP_demos_LLM]
  globs := #[`SimpleC.EE.QCP_demos_LLM.*]

lean_lib LLMBench where
  roots := #[`SimpleC.EE.LLM_bench]
  globs := #[`SimpleC.EE.LLM_bench.*]

lean_lib QCPDemosTutorial where
  roots := #[`SimpleC.EE.QCP_demos_tutorial]
  globs := #[`SimpleC.EE.QCP_demos_tutorial.*]

lean_lib QCPDemosHuman where
  roots := #[`SimpleC.EE.QCP_demos_human]
  globs := #[`SimpleC.EE.QCP_demos_human.*]

lean_lib TestCodeVerify where
  roots := #[`SimpleC.EE.test_code_verify]
  globs := #[`SimpleC.EE.test_code_verify.*]

lean_lib QCPStdlib where
  roots := #[`SimpleC.stdlib]
  globs := #[`SimpleC.stdlib.*]

lean_lib QCPVerification where
  -- Prelude modules belong to separationlogic; this package owns BuiltIn only.
  roots := #[`SimpleC.Verification.BuiltIn]
  -- BuiltIn has submodules but no BuiltIn.lean umbrella module.
  globs := #[`SimpleC.Verification.BuiltIn.+]

lean_lib QCPIntPtrArray2Verification where
  roots := #[
    `SimpleC.Verification.int_ptr_array2_strategy_goal,
    `SimpleC.Verification.int_ptr_array2_strategy_proof,
    `SimpleC.Verification.int_ptr_array2_strategy_goal_check
  ]

lean_lib UpstreamLibraryChecks where
  roots := #[`UpstreamLibraryChecks]

@[default_target]
lean_lib UpstreamVerificationExamples where
  roots := #[
    `SimpleC.EE.avl_shape,
    `SimpleC.EE.avl_strategy_goal,
    `SimpleC.EE.avl_strategy_proof,
    `SimpleC.EE.common_strategy_goal,
    `SimpleC.EE.common_strategy_proof,
    `SimpleC.EE.eval_automation_tests,
    `SimpleC.EE.eval_goal,
    `SimpleC.EE.eval_goal_check,
    `SimpleC.EE.eval_lib,
    `SimpleC.EE.eval_proof_auto,
    `SimpleC.EE.eval_proof_manual,
    `SimpleC.EE.eval_strategy_goal,
    `SimpleC.EE.eval_strategy_proof,
    `SimpleC.EE.kmp_rel_goal,
    `SimpleC.EE.kmp_rel_lib,
    `SimpleC.EE.kmp_rel_proof_manual,
    `SimpleC.EE.mixed_ptr_array_strategy_goal,
    `SimpleC.EE.mixed_ptr_array_strategy_proof,
    `SimpleC.EE.ptr_array_strategy_goal,
    `SimpleC.EE.ptr_array_strategy_proof,
    `SimpleC.EE.safeexecE_strategy_goal,
    `SimpleC.EE.safeexecE_strategy_proof,
    `SimpleC.EE.safeexec_strategy_goal,
    `SimpleC.EE.safeexec_strategy_proof,
    `SimpleC.EE.sll_lib,
    `SimpleC.EE.sll_merge_rel_lib,
    `SimpleC.EE.sll_shape_lib,
    `SimpleC.EE.sll_shape_strategy_goal,
    `SimpleC.EE.sll_shape_strategy_proof,
    `SimpleC.EE.sll_split_while_goal,
    `SimpleC.EE.sll_split_while_proof_manual,
    `SimpleC.EE.undef_ptr_array_strategy_goal,
    `SimpleC.EE.undef_ptr_array_strategy_proof,
    `SimpleC.EE.undef_uint_array_strategy_goal,
    `SimpleC.EE.undef_uint_array_strategy_proof
  ]
