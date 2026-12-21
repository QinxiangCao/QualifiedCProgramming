From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.fme Require Export fme_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.fme.fme_lib.
Module Export ProgramPredicates := fme_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module lia_deduction.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "InequList"; i32], i32)%ctype :=
  fun F =>
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], i32)%ctype
  (fun '((_ as pr), (_ as n)) =>
  (EX (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  “ (LP_abs_in_int_range (n + 1 ) l1 ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (BP0_2: Z) ,
  “ (retval = (-1)) ”
  &&  ((pr) # Ptr  |-> p1)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&(((RE_const (BP0_2) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_2) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_2) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))
(orp
  (EX (p2: Z)  (BP0_3: Z) ,
  “ (retval = 1) ”
  &&  “ (UNSAT l1 ) ”
  &&  ((pr) # Ptr  |-> p2)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_3)
  **  ((&(((RE_const (BP0_3) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_3) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_3) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2: (@list Constraint))  (BP0_4: Z) ,
  “ (retval = 0) ”
  &&  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_4)
  **  ((&(((RE_const (BP0_4) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_4) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_4) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)))))
  F.
End WithCEnv.
End lia_deduction.
Module real_shadow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "InequList"; i32], i32)%ctype :=
  fun F =>
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], i32)%ctype
  (fun '((_ as pr), (_ as n)) =>
  (EX (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  “ (LP_abs_in_int_range (n + 1 ) l1 ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (“ (retval = 1) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p1)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))))
  F.
End WithCEnv.
End real_shadow.
Module generate_new_constraint_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "InequList";  * struct "InequList"; i32; i32;  * struct "InequList"],  * struct "InequList")%ctype :=
  fun F =>
ALL (n: Z),
ALL (l1: (@list Constraint)),
ALL (l2: (@list Constraint)),
ALL (l_init: (@list Constraint)),
HoareFun ([ * struct "InequList";  * struct "InequList"; i32; i32;  * struct "InequList"],  * struct "InequList")%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) =>
  (“ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (InequList_nth_pos cur_num l1 ) ”
  &&  “ (InequList_nth_neg cur_num l2 ) ”
  &&  “ (LP_abs_in_int_range n l1 ) ”
  &&  “ (LP_abs_in_int_range n l2 ) ”
  &&  “ (LP_abs_in_int_range n l_init ) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList init n l_init )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) retval =>
(orp
  (“ (retval = 0) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 ))
  (EX (l3: (@list Constraint))  (l4: (@list Constraint)) ,
  “ (generate_new_constraints cur_num l1 l2 l4 ) ”
  &&  “ (l3 = ((@app Constraint) (l4) (l_init))) ”
  &&  “ (LP_abs_in_int_range n l3 ) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList retval n l3 ))))
  F.
End WithCEnv.
End generate_new_constraint_list.
Module generate_new_constr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32],  * i32)%ctype :=
  fun F =>
ALL (c1: Constraint),
ALL (c2: Constraint),
HoareFun ([ * i32;  * i32; i32; i32],  * i32)%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) =>
  (“ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ ((num + 1 ) <= INT_MAX) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ ((coef_Znth (cur_num) (c1) (0)) > 0) ”
  &&  “ ((coef_Znth (cur_num) (c1) (0)) <= INT_MAX) ”
  &&  “ ((coef_Znth (cur_num) (c2) (0)) < 0) ”
  &&  “ ((-(coef_Znth (cur_num) (c2) (0))) <= INT_MAX) ”
  &&  (coef_array r1 (num + 1 ) c1 )
  **  (coef_array r2 (num + 1 ) c2 )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) retval =>
(orp
  (EX (c3: Constraint) ,
  “ (retval <> 0) ”
  &&  “ (generate_new_constraint cur_num c1 c2 c3 ) ”
  &&  “ (abs_in_int_range (num + 1 ) c3 ) ”
  &&  (coef_array r1 (num + 1 ) c1 )
  **  (coef_array r2 (num + 1 ) c2 )
  **  (coef_array retval (num + 1 ) c3 ))
  (“ (retval = 0) ”
  &&  (coef_array r1 (num + 1 ) c1 )
  **  (coef_array r2 (num + 1 ) c2 ))))
  F.
End WithCEnv.
End generate_new_constr.
Module eliminate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "InequList"; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Constraint)),
ALL (BP0: Z),
HoareFun ([ * struct "InequList"; i32], void)%ctype
  (fun '((_ as r), (_ as num)) =>
  (“ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (LP_abs_in_int_range n l ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ (eliminate_xn num l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (InequList_nth_pos num up ) ”
  &&  “ (InequList_nth_neg num lo ) ”
  &&  “ (LP_abs_in_int_range n up ) ”
  &&  “ (LP_abs_in_int_range n lo ) ”
  &&  “ (LP_abs_in_int_range n re ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
  F.
End WithCEnv.
End eliminate.
Module free_InequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "InequList"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Constraint)),
HoareFun ([ * struct "InequList"], void)%ctype
  (fun p =>
  ((InequList p n l )))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_InequList.
Module ConsInequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * struct "InequList"],  * struct "InequList")%ctype :=
  fun F =>
ALL (n: Z),
ALL (c0: Constraint),
ALL (l0: (@list Constraint)),
HoareFun ([ * i32;  * struct "InequList"],  * struct "InequList")%ctype
  (fun '((_ as c), (_ as l)) =>
  (“ (c <> 0) ”
  &&  (coef_array c n c0 )
  **  (InequList l n l0 )))
  (fun '((_ as c), (_ as l)) retval =>
  ((InequList retval n ((@cons Constraint) (c0) (l0)) )))
  F.
End WithCEnv.
End ConsInequList.
Module NilInequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "InequList")%ctype :=
  fun F =>
HoareFun ([],  * struct "InequList")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval = 0) ”
  &&  emp))
  F.
End WithCEnv.
End NilInequList.
Module check_add_safe.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ ((-INT_MAX) <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ ((-INT_MAX) <= y) ”
  &&  “ (y <= INT_MAX) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
(orp
  (“ (retval = 0) ”
  &&  emp)
  (“ (retval = 1) ”
  &&  “ ((-INT_MAX) <= (x + y )) ”
  &&  “ ((x + y ) <= INT_MAX) ”
  &&  emp)))
  F.
End WithCEnv.
End check_add_safe.
Module gcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ (0 < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= INT_MAX) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (Zgcd (a) (b))) ”
  &&  emp))
  F.
End WithCEnv.
End gcd.
Module free_coef_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (c0: Constraint),
HoareFun ([ * i32], void)%ctype
  (fun c =>
  ((coef_array c n c0 )))
  (fun c (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_coef_array.
Module free_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "InequList"], void)%ctype :=
  fun F =>
ALL (p_coef: Z),
ALL (p_next: Z),
HoareFun ([ * struct "InequList"], void)%ctype
  (fun p =>
  (((&(((RE_const (p) (FET_struct "InequList"))) ->ₛ "coef")) # Ptr  |-> p_coef)
  **  ((&(((RE_const (p) (FET_struct "InequList"))) ->ₛ "next")) # Ptr  |-> p_next)))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_list_cell.
Module malloc_coef_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype :=
  fun F =>
HoareFun ([i32],  * i32)%ctype
  (fun len =>
  (TT && emp ))
  (fun len retval =>
  (EX (l: Constraint) ,
  “ (retval <> 0) ”
  &&  “ (abs_in_int_range len l ) ”
  &&  (coef_array retval len l )))
  F.
End WithCEnv.
End malloc_coef_array.
Module malloc_InequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "InequList")%ctype :=
  fun F =>
HoareFun ([],  * struct "InequList")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "InequList"))) ->ₛ "coef")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "InequList"))) ->ₛ "next")) # Ptr  |->_)))
  F.
End WithCEnv.
End malloc_InequList.
End Specs.

Module FnPtrSpec.
Module lia_deduction.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "lia_deduction" ) ) Specs.lia_deduction.default.
End WithCEnv.
End lia_deduction.
Module real_shadow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "real_shadow" ) ) Specs.real_shadow.default.
End WithCEnv.
End real_shadow.
Module generate_new_constraint_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "generate_new_constraint_list" ) ) Specs.generate_new_constraint_list.default.
End WithCEnv.
End generate_new_constraint_list.
Module generate_new_constr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "generate_new_constr" ) ) Specs.generate_new_constr.default.
End WithCEnv.
End generate_new_constr.
Module eliminate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "eliminate" ) ) Specs.eliminate.default.
End WithCEnv.
End eliminate.
Module free_InequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_InequList" ) ) Specs.free_InequList.default.
End WithCEnv.
End free_InequList.
Module ConsInequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ConsInequList" ) ) Specs.ConsInequList.default.
End WithCEnv.
End ConsInequList.
Module NilInequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "NilInequList" ) ) Specs.NilInequList.default.
End WithCEnv.
End NilInequList.
Module check_add_safe.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "check_add_safe" ) ) Specs.check_add_safe.default.
End WithCEnv.
End check_add_safe.
Module gcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gcd" ) ) Specs.gcd.default.
End WithCEnv.
End gcd.
Module free_coef_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_coef_array" ) ) Specs.free_coef_array.default.
End WithCEnv.
End free_coef_array.
Module free_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_cell" ) ) Specs.free_list_cell.default.
End WithCEnv.
End free_list_cell.
Module malloc_coef_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_coef_array" ) ) Specs.malloc_coef_array.default.
End WithCEnv.
End malloc_coef_array.
Module malloc_InequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_InequList" ) ) Specs.malloc_InequList.default.
End WithCEnv.
End malloc_InequList.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
