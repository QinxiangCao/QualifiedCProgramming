From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.minisat Require Export vec_qcp_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_lib.
Module Export ProgramPredicates := vec_qcp_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t";  * void], void)%ctype
  (fun '((_ as v), (_ as e)) =>
  (“ ((@In Z) e l ) ”
  &&  (Vecp.rep v l )))
  (fun '((_ as v), (_ as e)) (_ : unit) =>
  (EX (k: Z) ,
  “ ((@first_occurrence Z) e l k ) ”
  &&  (Vecp.rep v ((@remove_nth Z) (k) (l)) )))
  F.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t";  * void], void)%ctype
  (fun '((_ as v), (_ as e)) =>
  ((Vecp.rep v l )))
  (fun '((_ as v), (_ as e)) (_ : unit) =>
  ((Vecp.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )))
  F.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32], void)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t"; i32], void)%ctype
  (fun '((_ as v), (_ as k)) =>
  (“ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (l))) ”
  &&  (Vecp.rep_ptr v p l )))
  (fun '((_ as v), (_ as k)) (_ : unit) =>
  (“ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) = k) ”
  &&  (Vecp.rep_ptr v p ((@sublist Z) (0) (k) (l)) )))
  F.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], i32)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t"], i32)%ctype
  (fun v =>
  ((Vecp.rep_ptr v p l )))
  (fun v retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (Vecp.rep_ptr v p l )))
  F.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"],  *  * void)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t"],  *  * void)%ctype
  (fun v =>
  ((Vecp.rep_ptr v p l )))
  (fun v retval =>
  (“ (retval = p) ”
  &&  (Vecp.rep_ptr v p l )))
  F.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t"], void)%ctype
  (fun v =>
  ((Vecp.rep v l )))
  (fun v (_ : unit) =>
  ((Vecp.shell v )))
  F.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "vecp_t"], void)%ctype
  (fun v =>
  ((Vecp.shell v )))
  (fun v (_ : unit) =>
  ((Vecp.rep v (@nil Z) )))
  F.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "veci_t"; i32], void)%ctype
  (fun '((_ as v), (_ as e)) =>
  ((Veci.rep v l )))
  (fun '((_ as v), (_ as e)) (_ : unit) =>
  ((Veci.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )))
  F.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun cap =>
  (“ (0 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  emp))
  (fun cap retval =>
(orp
  (“ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  emp)
  (“ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  emp)))
  F.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "veci_t"; i32], void)%ctype
  (fun '((_ as v), (_ as k)) =>
  (“ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (l))) ”
  &&  (Veci.rep_ptr v p l )))
  (fun '((_ as v), (_ as k)) (_ : unit) =>
  (“ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) = k) ”
  &&  (Veci.rep_ptr v p ((@sublist Z) (0) (k) (l)) )))
  F.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], i32)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "veci_t"], i32)%ctype
  (fun v =>
  ((Veci.rep_ptr v p l )))
  (fun v retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (Veci.rep_ptr v p l )))
  F.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"],  * i32)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "veci_t"],  * i32)%ctype
  (fun v =>
  ((Veci.rep_ptr v p l )))
  (fun v retval =>
  (“ (retval = p) ”
  &&  (Veci.rep_ptr v p l )))
  F.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "veci_t"], void)%ctype
  (fun v =>
  ((Veci.rep v l )))
  (fun v (_ : unit) =>
  ((Veci.shell v )))
  F.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "veci_t"], void)%ctype
  (fun v =>
  ((Veci.shell v )))
  (fun v (_ : unit) =>
  ((Veci.rep v (@nil Z) )))
  F.
End WithCEnv.
End veci_new.
End Specs.

Module FnPtrSpec.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_remove" ) ) Specs.vecp_remove.default.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_push" ) ) Specs.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_resize" ) ) Specs.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_size" ) ) Specs.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_begin" ) ) Specs.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_delete" ) ) Specs.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_new" ) ) Specs.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_push" ) ) Specs.veci_push.default.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_next_capacity" ) ) Specs.vec_next_capacity.default.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_resize" ) ) Specs.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_size" ) ) Specs.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_begin" ) ) Specs.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_delete" ) ) Specs.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_new" ) ) Specs.veci_new.default.
End WithCEnv.
End veci_new.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_qcp_h_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
