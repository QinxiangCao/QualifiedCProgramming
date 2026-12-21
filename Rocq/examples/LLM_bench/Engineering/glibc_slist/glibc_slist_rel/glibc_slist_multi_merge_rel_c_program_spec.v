From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Export glibc_slist_multi_merge_rel_c_program.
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
Require Import glibc_slist_multi_merge_rel_lib.
Module Export ProgramPredicates := glibc_slist_multi_merge_rel_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module glibc_slist_clean_multi_merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (l3: (@list Z)),
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (EX (l4: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4)) X ) ”
  &&  (sll retval l4 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (l3: (@list Z)),
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  ((sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (EX (l4: (@list Z)) ,
  “ ((@Permutation Z) l4 ((@app Z) (((@app Z) (l1) (l2))) (l3)) ) ”
  &&  (sll retval l4 )))
  F.
End WithCEnv.
End glibc_slist_clean_multi_merge.
Module list_append_raw.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.list_append_raw.low_level_spec_aux.
End WithCEnv.
End list_append_raw.
Module list_tail.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.list_tail.low_level_spec_aux.
End WithCEnv.
End list_tail.
Module glibc_slist_clean_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"], void)%ctype := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.glibc_slist_clean_free.low_level_spec_aux.
End WithCEnv.
End glibc_slist_clean_free.
Module free_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.free_list_node.default.
End WithCEnv.
End free_list_node.
Module malloc_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "list")%ctype := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.Specs.malloc_list_node.default.
End WithCEnv.
End malloc_list_node.
End Specs.

Module FnPtrSpec.
Module glibc_slist_clean_multi_merge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_multi_merge" ) ) Specs.glibc_slist_clean_multi_merge.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_multi_merge" ) ) Specs.glibc_slist_clean_multi_merge.high_level_spec.
End WithCEnv.
End glibc_slist_clean_multi_merge.
Module list_append_raw.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec_aux : Assertion := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.FnPtrSpec.list_append_raw.low_level_spec_aux.
End WithCEnv.
End list_append_raw.
Module list_tail.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec_aux : Assertion := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.FnPtrSpec.list_tail.low_level_spec_aux.
End WithCEnv.
End list_tail.
Module glibc_slist_clean_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition low_level_spec_aux : Assertion := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.FnPtrSpec.glibc_slist_clean_free.low_level_spec_aux.
End WithCEnv.
End glibc_slist_clean_free.
Module free_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.FnPtrSpec.free_list_node.default.
End WithCEnv.
End free_list_node.
Module malloc_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_clean_data_h_program_spec.FnPtrSpec.malloc_list_node.default.
End WithCEnv.
End malloc_list_node.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv glibc_slist_multi_merge_rel_c_program.ProgramArch.pointer_model}.
Definition glibc_slist_clean_multi_merge_sig : FuncSig := ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype.

Definition glibc_slist_clean_multi_merge_low_level_spec : naive_C_Rules.Spec glibc_slist_clean_multi_merge_sig :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (l3: (@list Z)),
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (EX (l4: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4)) X ) ”
  &&  (sll retval l4 )))
  F.

Definition glibc_slist_clean_multi_merge_high_level_spec : naive_C_Rules.Spec glibc_slist_clean_multi_merge_sig :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (l3: (@list Z)),
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  ((sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (EX (l4: (@list Z)) ,
  “ ((@Permutation Z) l4 ((@app Z) (((@app Z) (l1) (l2))) (l3)) ) ”
  &&  (sll retval l4 )))
  F.

End NamedFunctionSpecs.
