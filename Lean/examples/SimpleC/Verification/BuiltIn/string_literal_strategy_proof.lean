import SimpleC.Verification.BuiltIn.string_literal_strategy_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace SimpleC.Verification.BuiltIn.string_literal_strategy_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance string_literalStrategyProofSacContext : SacContext := { CRules := naive_C_Rules }

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem literal_context_eq : proofRules.store_stringLit = naive_C_Rules.store_stringLit := rfl
private theorem string_context_eq : proofRules.store_string = naive_C_Rules.store_string := rfl
private theorem char_context_eq : proofRules.CharArray = naive_C_Rules.CharArray := rfl



theorem string_literal_strategy1_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy1 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy1
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  subst addr
  sep_apply (naive_C_Rules.GlobalStrings_split LitMap s)
  all_goals entailer!
  all_goals first
    | (apply Automation.apply_sepcon_adjoint_rule; entailer!)
    | (simp only [AggregateRules.store_stringLit, AggregateRules.store_string, SimpleC.SL.StringLib.StringLibSig.store_stringLit, SimpleC.SL.StringLib.StringLibSig.store_string]; entailer!)

theorem string_literal_strategy2_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy2 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy2
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  exact naive_C_Rules.GlobalStrings_merge LitMap s

theorem string_literal_strategy3_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy3 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy3
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  subst addr
  sep_apply (naive_C_Rules.GlobalStrings_missing_split LitMap l s (by assumption))
  all_goals entailer!
  all_goals first
    | (apply Automation.apply_sepcon_adjoint_rule; entailer!)
    | (simp only [AggregateRules.store_stringLit, AggregateRules.store_string, SimpleC.SL.StringLib.StringLibSig.store_stringLit, SimpleC.SL.StringLib.StringLibSig.store_string]; entailer!)

theorem string_literal_strategy4_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy4 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy4
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  exact naive_C_Rules.GlobalStrings_missing_merge LitMap l s

theorem string_literal_strategy5_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy5 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy5
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals (Intros_r v; apply Automation.apply_sepcon_adjoint_rule; entailer!)

theorem string_literal_strategy6_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy6 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy6
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals try simp_all only [StringNotIn, StringLookup, List.mem_nil_iff, List.mem_cons, not_false_eq_true, not_or, and_self]
  all_goals first
    | (apply Automation.apply_sepcon_adjoint_rule; entailer!)
    | (simp only [AggregateRules.store_stringLit, AggregateRules.store_string, SimpleC.SL.StringLib.StringLibSig.store_stringLit, SimpleC.SL.StringLib.StringLibSig.store_string]; entailer!)

theorem string_literal_strategy7_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy7 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy7
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  subst addr
  intro state hs
  exact naive_C_Rules.GlobalStrings_split_existing LitMap s state
    (naive_C_Rules.toContext.derivable1_sepcon_comm _ _ state hs)

theorem string_literal_strategy8_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy8 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy8
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals (Intros_r v; apply Automation.apply_sepcon_adjoint_rule; entailer!)

theorem string_literal_strategy9_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy9 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy9
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals try simp_all only [StringNotIn, StringLookup, List.mem_nil_iff, List.mem_cons, not_false_eq_true, not_or, and_self]
  all_goals first
    | (apply Automation.apply_sepcon_adjoint_rule; entailer!)
    | (simp only [AggregateRules.store_stringLit, AggregateRules.store_string, SimpleC.SL.StringLib.StringLibSig.store_stringLit, SimpleC.SL.StringLib.StringLibSig.store_string]; entailer!)

theorem string_literal_strategy10_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy10 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy10
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals try simp_all only [StringNotIn, StringLookup, List.mem_nil_iff, List.mem_cons, not_false_eq_true, not_or, and_self]
  all_goals first
    | (apply Automation.apply_sepcon_adjoint_rule; entailer!)
    | (simp only [AggregateRules.store_stringLit, AggregateRules.store_string, SimpleC.SL.StringLib.StringLibSig.store_stringLit, SimpleC.SL.StringLib.StringLibSig.store_string]; entailer!)

theorem string_literal_strategy11_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy11 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy11
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals try simp_all only [StringNotIn, StringLookup, List.mem_nil_iff, List.mem_cons, not_false_eq_true, not_or, and_self]
  all_goals (Intros_r v; apply Automation.apply_sepcon_adjoint_rule; entailer!)

theorem string_literal_strategy12_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy12 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy12
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals try simp_all only [StringNotIn, StringLookup, List.mem_nil_iff, List.mem_cons, not_false_eq_true, not_or, and_self]
  all_goals first
    | (apply Automation.apply_sepcon_adjoint_rule; entailer!)
    | (simp only [AggregateRules.store_stringLit, AggregateRules.store_string, SimpleC.SL.StringLib.StringLibSig.store_stringLit, SimpleC.SL.StringLib.StringLibSig.store_string]; entailer!)

theorem string_literal_strategy13_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy13 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy13
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals try simp_all only [StringNotIn, StringLookup, List.mem_nil_iff, List.mem_cons, not_false_eq_true, not_or, and_self]
  all_goals first
    | (apply Automation.apply_sepcon_adjoint_rule; entailer!)
    | (simp only [AggregateRules.store_stringLit, AggregateRules.store_string, SimpleC.SL.StringLib.StringLibSig.store_stringLit, SimpleC.SL.StringLib.StringLibSig.store_string]; entailer!)

theorem string_literal_strategy14_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy14 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy14
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals try simp_all only [StringNotIn, StringLookup, List.mem_nil_iff, List.mem_cons, not_false_eq_true, not_or, and_self]
  all_goals first
    | (apply Automation.apply_sepcon_adjoint_rule; entailer!)
    | (simp only [AggregateRules.store_stringLit, AggregateRules.store_string, SimpleC.SL.StringLib.StringLibSig.store_stringLit, SimpleC.SL.StringLib.StringLibSig.store_string]; entailer!)

theorem string_literal_strategy15_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy15 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy15
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals first
    | (apply Automation.apply_sepcon_adjoint_rule; entailer!)
    | (simp only [AggregateRules.store_stringLit, AggregateRules.store_string, SimpleC.SL.StringLib.StringLibSig.store_stringLit, SimpleC.SL.StringLib.StringLibSig.store_string]; entailer!)

theorem string_literal_strategy16_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy16 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy16
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals first
    | (apply Automation.apply_sepcon_adjoint_rule; entailer!)
    | (simp only [AggregateRules.store_stringLit, AggregateRules.store_string, SimpleC.SL.StringLib.StringLibSig.store_stringLit, SimpleC.SL.StringLib.StringLibSig.store_string]; entailer!)

theorem string_literal_strategy17_correctness : SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy17 := by
  unfold SimpleC.Verification.BuiltIn.string_literal_strategy_goal.string_literal_strategy17
  try simp only [literal_context_eq, string_context_eq, char_context_eq]
  pre_process
  all_goals entailer!
  all_goals try simp_all only [StringNotIn, StringLookup, List.mem_nil_iff, List.mem_cons, not_false_eq_true, not_or, and_self]
  all_goals first
    | (apply Automation.apply_sepcon_adjoint_rule; entailer!)
    | (simp only [AggregateRules.store_stringLit, AggregateRules.store_string, SimpleC.SL.StringLib.StringLibSig.store_stringLit, SimpleC.SL.StringLib.StringLibSig.store_string]; entailer!)

end SimpleC.Verification.BuiltIn.string_literal_strategy_proof
