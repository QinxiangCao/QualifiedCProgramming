From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Export glibc_slist_free_rel_c_program.
Require Import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import glibc_slist_lib.
Require Import glibc_slist_free_rel_lib.
Module Export ProgramPredicates := glibc_slist_free_rel_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module list_append_raw.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_free_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.list_append_raw.low_level_spec_aux.
End WithCEnv.
End list_append_raw.
Module list_tail.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_free_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.list_tail.low_level_spec_aux.
End WithCEnv.
End list_tail.
Module glibc_slist_clean_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_free_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
ALL (X: (unit -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  (“ ((@safeExec unit unit) (@ATrue unit) (glibc_slist_clean_free_M (l1)) X ) ”
  &&  (sll x l1 )))
  (fun x (_ : unit) =>
  (“ ((@safeExec unit unit) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ unit) (tt)) X ) ”
  &&  emp))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  ((sll x l1 )))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"], void)%ctype := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.glibc_slist_clean_free.low_level_spec_aux.
End WithCEnv.
End glibc_slist_clean_free.
Module free_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_free_rel_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.free_list_node.default.
End WithCEnv.
End free_list_node.
Module malloc_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_free_rel_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "list")%ctype := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.malloc_list_node.default.
End WithCEnv.
End malloc_list_node.
End Specs.

Module FnPtrSpec.
Module list_append_raw.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_free_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec_aux : Assertion := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.FnPtrSpec.list_append_raw.low_level_spec_aux.
End WithCEnv.
End list_append_raw.
Module list_tail.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_free_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec_aux : Assertion := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.FnPtrSpec.list_tail.low_level_spec_aux.
End WithCEnv.
End list_tail.
Module glibc_slist_clean_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_free_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_free" ) ) Specs.glibc_slist_clean_free.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_free" ) ) Specs.glibc_slist_clean_free.high_level_spec.
Definition low_level_spec_aux : Assertion := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.FnPtrSpec.glibc_slist_clean_free.low_level_spec_aux.
End WithCEnv.
End glibc_slist_clean_free.
Module free_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_free_rel_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.FnPtrSpec.free_list_node.default.
End WithCEnv.
End free_list_node.
Module malloc_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_free_rel_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.FnPtrSpec.malloc_list_node.default.
End WithCEnv.
End malloc_list_node.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_free_rel_c_program.ProgramArch.pointer_model}.
Definition glibc_slist_clean_free_sig : FuncSig := ([ * struct "list"], void)%ctype.

Definition glibc_slist_clean_free_low_level_spec : naive_C_Rules.Spec glibc_slist_clean_free_sig :=
  fun F =>
ALL (X: (unit -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  (“ ((@safeExec unit unit) (@ATrue unit) (glibc_slist_clean_free_M (l1)) X ) ”
  &&  (sll x l1 )))
  (fun x (_ : unit) =>
  (“ ((@safeExec unit unit) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ unit) (tt)) X ) ”
  &&  emp))
  F.

Definition glibc_slist_clean_free_high_level_spec : naive_C_Rules.Spec glibc_slist_clean_free_sig :=
  fun F =>
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  ((sll x l1 )))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.

Definition glibc_slist_clean_free_low_level_spec_aux : naive_C_Rules.Spec glibc_slist_clean_free_sig :=
  fun F =>
ALL B : Type,
ALL (cont: (unit -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit B) ((glibc_slist_clean_free_M (l1))) (cont)) X ) ”
  &&  (sll x l1 )))
  (fun x (_ : unit) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit B) (((@Monad.ret ( MonadErr.M  unit) _ unit) (tt))) (cont)) X ) ”
  &&  emp))
  F.

End NamedFunctionSpecs.
