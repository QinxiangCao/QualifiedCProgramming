From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Engineering.minisat Require Export vec_c_program.
Import naive_C_Rules.
Require Import vec_lib.
Module Export ProgramPredicates := vec_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (buf: Z),
ALL (cap: Z),
HoareFun ([ * struct "vecp_t";  * void], void)%ctype
  (fun '((_ as v), (_ as e)) =>
  (“ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX))) ”
  &&  (vecp_raw v buf cap xs )))
  (fun '((_ as v), (_ as e)) (_ : unit) =>
  (EX (buf2: Z)  (cap2: Z) ,
  “ (vec_push_result ((@Zlength Z) (xs)) buf cap buf2 cap2 ) ”
  &&  (vecp_raw v buf2 cap2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )))
  F.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (buf: Z),
ALL (cap: Z),
HoareFun ([ * struct "vecp_t"; i32], void)%ctype
  (fun '((_ as v), (_ as k)) =>
  (“ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (xs))) ”
  &&  (vecp_raw v buf cap xs )))
  (fun '((_ as v), (_ as k)) (_ : unit) =>
  ((vecp_raw v buf cap ((@sublist Z) (0) (k) (xs)) )))
  F.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "vecp_t"], i32)%ctype
  (fun v =>
  ((store_vecp v xs )))
  (fun v retval =>
  (“ (retval = ((@Zlength Z) (xs))) ”
  &&  (store_vecp v xs )))
  F.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"],  *  * void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "vecp_t"],  *  * void)%ctype
  (fun v =>
  ((store_vecp v xs )))
  (fun v retval =>
  (EX (cap: Z) ,
  (vecp_raw v retval cap xs )))
  F.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "vecp_t"], void)%ctype
  (fun v =>
  ((store_vecp v xs )))
  (fun v (_ : unit) =>
  ((vecp_shell v )))
  F.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "vecp_t"], void)%ctype
  (fun v =>
  ((vecp_shell v )))
  (fun v (_ : unit) =>
  (EX (buf: Z) ,
  (vecp_raw v buf 4 (@nil Z) )))
  F.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (buf: Z),
ALL (cap: Z),
HoareFun ([ * struct "veci_t"; i32], void)%ctype
  (fun '((_ as v), (_ as e)) =>
  (“ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX))) ”
  &&  (veci_raw v buf cap xs )))
  (fun '((_ as v), (_ as e)) (_ : unit) =>
  (EX (buf2: Z)  (cap2: Z) ,
  “ (vec_push_result ((@Zlength Z) (xs)) buf cap buf2 cap2 ) ”
  &&  (veci_raw v buf2 cap2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )))
  F.
End WithCEnv.
End veci_push.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (buf: Z),
ALL (cap: Z),
HoareFun ([ * struct "veci_t"; i32], void)%ctype
  (fun '((_ as v), (_ as k)) =>
  (“ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (xs))) ”
  &&  (veci_raw v buf cap xs )))
  (fun '((_ as v), (_ as k)) (_ : unit) =>
  ((veci_raw v buf cap ((@sublist Z) (0) (k) (xs)) )))
  F.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "veci_t"], i32)%ctype
  (fun v =>
  ((store_veci v xs )))
  (fun v retval =>
  (“ (retval = ((@Zlength Z) (xs))) ”
  &&  (store_veci v xs )))
  F.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"],  * i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "veci_t"],  * i32)%ctype
  (fun v =>
  ((store_veci v xs )))
  (fun v retval =>
  (EX (cap: Z) ,
  (veci_raw v retval cap xs )))
  F.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "veci_t"], void)%ctype
  (fun v =>
  ((store_veci v xs )))
  (fun v (_ : unit) =>
  ((veci_shell v )))
  F.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "veci_t"], void)%ctype
  (fun v =>
  ((veci_shell v )))
  (fun v (_ : unit) =>
  (EX (buf: Z) ,
  (veci_raw v buf 4 (@nil Z) )))
  F.
End WithCEnv.
End veci_new.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (cap: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  (IntArray.full ptr ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg ptr ((@Zlength Z) (xs)) cap )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
Definition free_ptr : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (cap: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  (PtrArray.full ptr ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg ptr ((@Zlength Z) (xs)) cap )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition realloc_int : naive_C_Rules.Spec ([ * void; u32],  * void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (oldcap: Z),
ALL (newcap: Z),
HoareFun ([ * void; u32],  * void)%ctype
  (fun '((_ as ptr), (_ as size)) =>
  (“ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= oldcap) ”
  &&  “ (oldcap <= newcap) ”
  &&  “ ((newcap * sizeof(INT) ) <= UINT_MAX) ”
  &&  “ (size = (newcap * sizeof(INT) )) ”
  &&  “ (vec_alloc_ok sizeof(INT) newcap ) ”
  &&  (IntArray.full ptr ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg ptr ((@Zlength Z) (xs)) oldcap )))
  (fun '((_ as ptr), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  “ (vec_alloc_ok sizeof(INT) newcap ) ”
  &&  (IntArray.full retval ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg retval ((@Zlength Z) (xs)) newcap )))
  F.
Definition realloc_ptr : naive_C_Rules.Spec ([ * void; u32],  * void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (oldcap: Z),
ALL (newcap: Z),
HoareFun ([ * void; u32],  * void)%ctype
  (fun '((_ as ptr), (_ as size)) =>
  (“ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= oldcap) ”
  &&  “ (oldcap <= newcap) ”
  &&  “ ((newcap * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (size = (newcap * sizeof(PTR) )) ”
  &&  “ (vec_alloc_ok sizeof(PTR) newcap ) ”
  &&  (PtrArray.full ptr ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg ptr ((@Zlength Z) (xs)) oldcap )))
  (fun '((_ as ptr), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  “ (vec_alloc_ok sizeof(PTR) newcap ) ”
  &&  (PtrArray.full retval ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg retval ((@Zlength Z) (xs)) newcap )))
  F.
End WithCEnv.
End realloc.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ ((cap * sizeof(INT) ) <= UINT_MAX) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  (IntArray.undef_full retval cap )))
  F.
Definition malloc_ptr : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ ((cap * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (size = (cap * sizeof(PTR) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  (PtrArray.undef_full retval cap )))
  F.
End WithCEnv.
End malloc.
End Specs.

Module FnPtrSpec.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_push" ) ) Specs.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_resize" ) ) Specs.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_size" ) ) Specs.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_begin" ) ) Specs.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_delete" ) ) Specs.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_new" ) ) Specs.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_push" ) ) Specs.veci_push.default.
End WithCEnv.
End veci_push.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_resize" ) ) Specs.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_size" ) ) Specs.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_begin" ) ) Specs.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_delete" ) ) Specs.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_new" ) ) Specs.veci_new.default.
End WithCEnv.
End veci_new.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
Definition free_ptr : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_ptr.
End WithCEnv.
End free.
Module realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition realloc_int : Assertion :=
  func_ptr_spec ( &( "realloc" ) ) Specs.realloc.realloc_int.
Definition realloc_ptr : Assertion :=
  func_ptr_spec ( &( "realloc" ) ) Specs.realloc.realloc_ptr.
End WithCEnv.
End realloc.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
Definition malloc_ptr : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_ptr.
End WithCEnv.
End malloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv vec_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv vec_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
