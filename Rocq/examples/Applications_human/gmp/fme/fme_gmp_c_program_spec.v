From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.fme Require Export fme_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.fme.fme_gmp_lib.
Local Open Scope monad.
Module Export ProgramPredicates := fme_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module lia_deduction.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ *  * struct "InequList"; i32], i32)%ctype :=
  fun F =>
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (X: ((Z * (@list Constraint)) -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], i32)%ctype
  (fun '((_ as pr), (_ as n)) =>
  (EX (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_prog (n) (l1)) X ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (retval = 1) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (0) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ *  * struct "InequList"; i32], i32)%ctype :=
  fun F =>
ALL B : Type,
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (c: ((Z * (@list Constraint)) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], i32)%ctype
  (fun '((_ as pr), (_ as n)) =>
  (EX (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * (@list Constraint)) B) ((lia_deduction_prog (n) (l1))) (c)) X ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (retval = 1) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * (@list Constraint)) (@ MonadErr.M  unit B)) (c) ((makepair (1) (l2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * (@list Constraint)) (@ MonadErr.M  unit B)) (c) ((makepair (0) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ *  * struct "InequList"; i32], i32)%ctype :=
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
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (BP0_2: Z) ,
  “ (retval = 1) ”
  &&  “ (UNSAT l1 ) ”
  &&  ((pr) # Ptr  |-> p2)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&(((RE_const (BP0_2) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_2) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_2) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2: (@list Constraint))  (BP0_3: Z) ,
  “ (retval = 0) ”
  &&  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_3)
  **  ((&(((RE_const (BP0_3) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_3) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_3) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))))
  F.
End WithCEnv.
End lia_deduction.
Module real_shadow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ *  * struct "InequList"; i32], void)%ctype :=
  fun F =>
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (X: ((@list Constraint) -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], void)%ctype
  (fun '((_ as pr), (_ as n)) =>
  (EX (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_prog (n) (l1)) X ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ *  * struct "InequList"; i32], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (c: ((@list Constraint) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], void)%ctype
  (fun '((_ as pr), (_ as n)) =>
  (EX (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) B) ((real_shadow_prog (n) (l1))) (c)) X ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit B)) (c) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ *  * struct "InequList"; i32], void)%ctype :=
  fun F =>
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], void)%ctype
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
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)))
  F.
End WithCEnv.
End real_shadow.
Module generate_new_constraint_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "InequList";  * struct "InequList"; i32; i32;  * struct "InequList"],  * struct "InequList")%ctype :=
  fun F =>
ALL (n: Z),
ALL (l1: (@list Constraint)),
ALL (l2: (@list Constraint)),
ALL (l_init: (@list Constraint)),
ALL (X: ((@list Constraint) -> (unit -> Prop))),
HoareFun ([ * struct "InequList";  * struct "InequList"; i32; i32;  * struct "InequList"],  * struct "InequList")%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) =>
  (“ ((@safeExec unit (@list Constraint)) (@ATrue unit) (generate_new_constraint_list_prog (cur_num) (l1) (l2) (l_init)) X ) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList init n l_init )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) retval =>
  (EX (l3: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l3)) X ) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList retval n l3 )))
  F.
Definition low_level_spec_aux_with_rel : naive_C_Rules.Spec ([ * struct "InequList";  * struct "InequList"; i32; i32;  * struct "InequList"],  * struct "InequList")%ctype :=
  fun F =>
ALL B : Type,
ALL (n: Z),
ALL (l1: (@list Constraint)),
ALL (l2: (@list Constraint)),
ALL (l_init: (@list Constraint)),
ALL (c: ((@list Constraint) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "InequList";  * struct "InequList"; i32; i32;  * struct "InequList"],  * struct "InequList")%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) B) ((generate_new_constraint_list_prog (cur_num) (l1) (l2) (l_init))) (c)) X ) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (InequList_nth_pos cur_num l1 ) ”
  &&  “ (InequList_nth_neg cur_num l2 ) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList init n l_init )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) retval =>
  (EX (l3: (@list Constraint))  (l4: (@list Constraint)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit B)) (c) (l3)) X ) ”
  &&  “ (generate_new_constraints cur_num l1 l2 l4 ) ”
  &&  “ (l3 = ((@app Constraint) (l4) (l_init))) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList retval n l3 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "InequList";  * struct "InequList"; i32; i32;  * struct "InequList"],  * struct "InequList")%ctype :=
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
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (InequList_nth_pos cur_num l1 ) ”
  &&  “ (InequList_nth_neg cur_num l2 ) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList init n l_init )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) retval =>
  (EX (l3: (@list Constraint))  (l4: (@list Constraint)) ,
  “ (generate_new_constraints cur_num l1 l2 l4 ) ”
  &&  “ (l3 = ((@app Constraint) (l4) (l_init))) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList retval n l3 )))
  F.
End WithCEnv.
End generate_new_constraint_list.
Module generate_new_constr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32],  * struct "__mpz_struct")%ctype :=
  fun F =>
ALL (c1: Constraint),
ALL (c2: Constraint),
ALL (X: (Constraint -> (unit -> Prop))),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32],  * struct "__mpz_struct")%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) =>
  (“ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) retval =>
  (EX (c3: Constraint) ,
  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Constraint) (c3)) X ) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array retval (num + 1 ) c3 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32],  * struct "__mpz_struct")%ctype :=
  fun F =>
ALL B : Type,
ALL (c1: Constraint),
ALL (c2: Constraint),
ALL (c: (Constraint -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32],  * struct "__mpz_struct")%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Constraint B) ((generate_new_constr_prog (cur_num) (c1) (c2))) (c)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) retval =>
  (EX (c3: Constraint) ,
  “ (retval <> 0) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf Constraint (@ MonadErr.M  unit B)) (c) (c3)) X ) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array retval (num + 1 ) c3 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32],  * struct "__mpz_struct")%ctype :=
  fun F =>
ALL (c1: Constraint),
ALL (c2: Constraint),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32],  * struct "__mpz_struct")%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) =>
  (“ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ ((coef_Znth (cur_num) (c1) (0)) > 0) ”
  &&  “ ((coef_Znth (cur_num) (c2) (0)) < 0) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) retval =>
  (EX (c3: Constraint) ,
  “ (retval <> 0) ”
  &&  “ (generate_new_constraint cur_num c1 c2 c3 ) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array retval (num + 1 ) c3 )))
  F.
End WithCEnv.
End generate_new_constr.
Module eliminate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "InequList"; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Constraint)),
ALL (X: (BP -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ * struct "InequList"; i32], void)%ctype
  (fun '((_ as r), (_ as num)) =>
  (“ ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit BP) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ BP) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
  F.
Definition low_level_spec_aux_with_rel : naive_C_Rules.Spec ([ * struct "InequList"; i32], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (n: Z),
ALL (l: (@list Constraint)),
ALL (c: (BP -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ * struct "InequList"; i32], void)%ctype
  (fun '((_ as r), (_ as num)) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ BP B) ((eliminate_prog (num) (l))) (c)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit B)) (c) (b)) X ) ”
  &&  “ (eliminate_xn num l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "InequList"; i32], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (n: Z),
ALL (l: (@list Constraint)),
ALL (c: (BP -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ * struct "InequList"; i32], void)%ctype
  (fun '((_ as r), (_ as num)) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ BP B) ((eliminate_prog (num) (l))) (c)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit B)) (c) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "InequList"; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Constraint)),
ALL (BP0: Z),
HoareFun ([ * struct "InequList"; i32], void)%ctype
  (fun '((_ as r), (_ as num)) =>
  (“ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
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
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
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
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "InequList"],  * struct "InequList")%ctype :=
  fun F =>
ALL (n: Z),
ALL (c0: Constraint),
ALL (l0: (@list Constraint)),
HoareFun ([ * struct "__mpz_struct";  * struct "InequList"],  * struct "InequList")%ctype
  (fun '((_ as c), (_ as l)) =>
  (“ (c <> 0) ”
  &&  (mpz_coef_array c n c0 )
  **  (InequList l n l0 )))
  (fun '((_ as c), (_ as l)) retval =>
  (“ (retval <> 0) ”
  &&  (InequList retval n ((@cons Constraint) (c0) (l0)) )))
  F.
End WithCEnv.
End ConsInequList.
Module NilInequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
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
Module mpz_addmul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z1: Z),
ALL (z2: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), ((_ as op1), (_ as op2))) =>
  ((store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  (fun '((_ as rop), ((_ as op1), (_ as op2))) (_ : unit) =>
  ((store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  F.
End WithCEnv.
End mpz_addmul.
Module mpz_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z1: Z),
ALL (z2: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), ((_ as op1), (_ as op2))) =>
  ((store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  (fun '((_ as rop), ((_ as op1), (_ as op2))) (_ : unit) =>
  ((store_Z rop (z1 * z2 ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  F.
End WithCEnv.
End mpz_mul.
Module mpz_divexact.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as q), ((_ as num), (_ as den))) =>
  (“ (q <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((zn ÷ zd ) * zd )) ”
  &&  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )))
  (fun '((_ as q), ((_ as num), (_ as den))) (_ : unit) =>
  ((store_Z q (zn ÷ zd ) )
  **  (store_Z num zn )
  **  (store_Z den zd )))
  F.
End WithCEnv.
End mpz_divexact.
Module mpz_gcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (zu: Z),
ALL (zv: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as g), ((_ as u), (_ as v))) =>
  ((store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )))
  (fun '((_ as g), ((_ as u), (_ as v))) (_ : unit) =>
  ((store_Z g (Zgcd (zu) (zv)) )
  **  (store_Z u zu )
  **  (store_Z v zv )))
  F.
End WithCEnv.
End mpz_gcd.
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  ((store_Z rop old )
  **  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  ((store_Z rop (-z) )
  **  (store_Z op z )))
  F.
End WithCEnv.
End mpz_neg.
Module mpz_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  ((store_Z rop old )
  **  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  ((store_Z rop z )
  **  (store_Z op z )))
  F.
End WithCEnv.
End mpz_set.
Module mpz_sgn.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], i32)%ctype
  (fun u =>
  ((store_Z u n )))
  (fun u retval =>
(orp
  (“ (n < 0) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z u n ))
(orp
  (“ (n = 0) ”
  &&  “ (retval = 0) ”
  &&  (store_Z u n ))
  (“ (n > 0) ”
  &&  “ (retval = 1) ”
  &&  (store_Z u n )))))
  F.
End WithCEnv.
End mpz_sgn.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun r =>
  ((store_Z r n )))
  (fun r (_ : unit) =>
  (EX (size: Z)  (cap: Z)  (ptr: Z) ,
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  F.
End WithCEnv.
End mpz_clear.
Module mpz_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition abs : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)))
  (fun x (_ : unit) =>
  ((store_Z x 0 )))
  F.
End WithCEnv.
End mpz_init.
Module free_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (ptr: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_mpz_struct.
Module malloc_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "__mpz_struct")%ctype :=
  fun F =>
HoareFun ([],  * struct "__mpz_struct")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)))
  F.
End WithCEnv.
End malloc_mpz_struct.
Module free_coef_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (c0: Constraint),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun c =>
  ((mpz_coef_array c n c0 )))
  (fun c (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_coef_array.
Module free_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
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
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "__mpz_struct")%ctype :=
  fun F =>
HoareFun ([i32],  * struct "__mpz_struct")%ctype
  (fun len =>
  (TT && emp ))
  (fun len retval =>
  (EX (l: Constraint) ,
  “ (retval <> 0) ”
  &&  “ ((coef_Zlength (l)) = len) ”
  &&  (mpz_coef_array retval len l )))
  F.
End WithCEnv.
End malloc_coef_array.
Module malloc_InequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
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
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "lia_deduction" ) ) Specs.lia_deduction.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "lia_deduction" ) ) Specs.lia_deduction.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "lia_deduction" ) ) Specs.lia_deduction.high_level_spec.
End WithCEnv.
End lia_deduction.
Module real_shadow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "real_shadow" ) ) Specs.real_shadow.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "real_shadow" ) ) Specs.real_shadow.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "real_shadow" ) ) Specs.real_shadow.high_level_spec.
End WithCEnv.
End real_shadow.
Module generate_new_constraint_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "generate_new_constraint_list" ) ) Specs.generate_new_constraint_list.low_level_spec.
Definition low_level_spec_aux_with_rel : Assertion :=
  func_ptr_spec ( &( "generate_new_constraint_list" ) ) Specs.generate_new_constraint_list.low_level_spec_aux_with_rel.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "generate_new_constraint_list" ) ) Specs.generate_new_constraint_list.high_level_spec.
End WithCEnv.
End generate_new_constraint_list.
Module generate_new_constr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "generate_new_constr" ) ) Specs.generate_new_constr.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "generate_new_constr" ) ) Specs.generate_new_constr.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "generate_new_constr" ) ) Specs.generate_new_constr.high_level_spec.
End WithCEnv.
End generate_new_constr.
Module eliminate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "eliminate" ) ) Specs.eliminate.low_level_spec.
Definition low_level_spec_aux_with_rel : Assertion :=
  func_ptr_spec ( &( "eliminate" ) ) Specs.eliminate.low_level_spec_aux_with_rel.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "eliminate" ) ) Specs.eliminate.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "eliminate" ) ) Specs.eliminate.high_level_spec.
End WithCEnv.
End eliminate.
Module free_InequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_InequList" ) ) Specs.free_InequList.default.
End WithCEnv.
End free_InequList.
Module ConsInequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ConsInequList" ) ) Specs.ConsInequList.default.
End WithCEnv.
End ConsInequList.
Module NilInequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "NilInequList" ) ) Specs.NilInequList.default.
End WithCEnv.
End NilInequList.
Module mpz_addmul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_addmul" ) ) Specs.mpz_addmul.default.
End WithCEnv.
End mpz_addmul.
Module mpz_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_mul" ) ) Specs.mpz_mul.neq.
End WithCEnv.
End mpz_mul.
Module mpz_divexact.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_divexact" ) ) Specs.mpz_divexact.default.
End WithCEnv.
End mpz_divexact.
Module mpz_gcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_gcd" ) ) Specs.mpz_gcd.default.
End WithCEnv.
End mpz_gcd.
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_neg" ) ) Specs.mpz_neg.neq.
End WithCEnv.
End mpz_neg.
Module mpz_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End WithCEnv.
End mpz_set.
Module mpz_sgn.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_sgn" ) ) Specs.mpz_sgn.default.
End WithCEnv.
End mpz_sgn.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End WithCEnv.
End mpz_clear.
Module mpz_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition abs : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.abs.
End WithCEnv.
End mpz_init.
Module free_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_mpz_struct" ) ) Specs.free_mpz_struct.default.
End WithCEnv.
End free_mpz_struct.
Module malloc_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mpz_struct" ) ) Specs.malloc_mpz_struct.default.
End WithCEnv.
End malloc_mpz_struct.
Module free_coef_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_coef_array" ) ) Specs.free_coef_array.default.
End WithCEnv.
End free_coef_array.
Module free_list_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_cell" ) ) Specs.free_list_cell.default.
End WithCEnv.
End free_list_cell.
Module malloc_coef_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_coef_array" ) ) Specs.malloc_coef_array.default.
End WithCEnv.
End malloc_coef_array.
Module malloc_InequList.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_InequList" ) ) Specs.malloc_InequList.default.
End WithCEnv.
End malloc_InequList.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutBoundPair : @RecordLayoutBoundPair CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutInequList : @RecordLayoutInequList CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv fme_gmp_c_program.ProgramArch.pointer_model}.
Definition lia_deduction_sig : FuncSig := ([ *  * struct "InequList"; i32], i32)%ctype.

Definition lia_deduction_low_level_spec : naive_C_Rules.Spec lia_deduction_sig :=
  fun F =>
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (X: ((Z * (@list Constraint)) -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], i32)%ctype
  (fun '((_ as pr), (_ as n)) =>
  (EX (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_prog (n) (l1)) X ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (retval = 1) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (0) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))))
  F.

Definition lia_deduction_low_level_spec_aux : naive_C_Rules.Spec lia_deduction_sig :=
  fun F =>
ALL B : Type,
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (c: ((Z * (@list Constraint)) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], i32)%ctype
  (fun '((_ as pr), (_ as n)) =>
  (EX (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * (@list Constraint)) B) ((lia_deduction_prog (n) (l1))) (c)) X ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (retval = 1) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * (@list Constraint)) (@ MonadErr.M  unit B)) (c) ((makepair (1) (l2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * (@list Constraint)) (@ MonadErr.M  unit B)) (c) ((makepair (0) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))))
  F.

Definition lia_deduction_high_level_spec : naive_C_Rules.Spec lia_deduction_sig :=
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
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (BP0_2: Z) ,
  “ (retval = 1) ”
  &&  “ (UNSAT l1 ) ”
  &&  ((pr) # Ptr  |-> p2)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&(((RE_const (BP0_2) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_2) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_2) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2: (@list Constraint))  (BP0_3: Z) ,
  “ (retval = 0) ”
  &&  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_3)
  **  ((&(((RE_const (BP0_3) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_3) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0_3) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_))))
  F.

Definition real_shadow_sig : FuncSig := ([ *  * struct "InequList"; i32], void)%ctype.

Definition real_shadow_low_level_spec : naive_C_Rules.Spec real_shadow_sig :=
  fun F =>
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (X: ((@list Constraint) -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], void)%ctype
  (fun '((_ as pr), (_ as n)) =>
  (EX (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_prog (n) (l1)) X ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)))
  F.

Definition real_shadow_low_level_spec_aux : naive_C_Rules.Spec real_shadow_sig :=
  fun F =>
ALL B : Type,
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (c: ((@list Constraint) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], void)%ctype
  (fun '((_ as pr), (_ as n)) =>
  (EX (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) B) ((real_shadow_prog (n) (l1))) (c)) X ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit B)) (c) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)))
  F.

Definition real_shadow_high_level_spec : naive_C_Rules.Spec real_shadow_sig :=
  fun F =>
ALL (p1: Z),
ALL (l1: (@list Constraint)),
ALL (BP0: Z),
HoareFun ([ *  * struct "InequList"; i32], void)%ctype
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
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)))
  F.

Definition generate_new_constraint_list_sig : FuncSig := ([ * struct "InequList";  * struct "InequList"; i32; i32;  * struct "InequList"],  * struct "InequList")%ctype.

Definition generate_new_constraint_list_low_level_spec : naive_C_Rules.Spec generate_new_constraint_list_sig :=
  fun F =>
ALL (n: Z),
ALL (l1: (@list Constraint)),
ALL (l2: (@list Constraint)),
ALL (l_init: (@list Constraint)),
ALL (X: ((@list Constraint) -> (unit -> Prop))),
HoareFun ([ * struct "InequList";  * struct "InequList"; i32; i32;  * struct "InequList"],  * struct "InequList")%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) =>
  (“ ((@safeExec unit (@list Constraint)) (@ATrue unit) (generate_new_constraint_list_prog (cur_num) (l1) (l2) (l_init)) X ) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList init n l_init )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) retval =>
  (EX (l3: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l3)) X ) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList retval n l3 )))
  F.

Definition generate_new_constraint_list_low_level_spec_aux_with_rel : naive_C_Rules.Spec generate_new_constraint_list_sig :=
  fun F =>
ALL B : Type,
ALL (n: Z),
ALL (l1: (@list Constraint)),
ALL (l2: (@list Constraint)),
ALL (l_init: (@list Constraint)),
ALL (c: ((@list Constraint) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "InequList";  * struct "InequList"; i32; i32;  * struct "InequList"],  * struct "InequList")%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) B) ((generate_new_constraint_list_prog (cur_num) (l1) (l2) (l_init))) (c)) X ) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (InequList_nth_pos cur_num l1 ) ”
  &&  “ (InequList_nth_neg cur_num l2 ) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList init n l_init )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) retval =>
  (EX (l3: (@list Constraint))  (l4: (@list Constraint)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit B)) (c) (l3)) X ) ”
  &&  “ (generate_new_constraints cur_num l1 l2 l4 ) ”
  &&  “ (l3 = ((@app Constraint) (l4) (l_init))) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList retval n l3 )))
  F.

Definition generate_new_constraint_list_high_level_spec : naive_C_Rules.Spec generate_new_constraint_list_sig :=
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
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (InequList_nth_pos cur_num l1 ) ”
  &&  “ (InequList_nth_neg cur_num l2 ) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList init n l_init )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), ((_ as cur_num), (_ as init))))) retval =>
  (EX (l3: (@list Constraint))  (l4: (@list Constraint)) ,
  “ (generate_new_constraints cur_num l1 l2 l4 ) ”
  &&  “ (l3 = ((@app Constraint) (l4) (l_init))) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList retval n l3 )))
  F.

Definition generate_new_constr_sig : FuncSig := ([ * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32],  * struct "__mpz_struct")%ctype.

Definition generate_new_constr_low_level_spec : naive_C_Rules.Spec generate_new_constr_sig :=
  fun F =>
ALL (c1: Constraint),
ALL (c2: Constraint),
ALL (X: (Constraint -> (unit -> Prop))),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32],  * struct "__mpz_struct")%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) =>
  (“ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) retval =>
  (EX (c3: Constraint) ,
  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Constraint) (c3)) X ) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array retval (num + 1 ) c3 )))
  F.

Definition generate_new_constr_low_level_spec_aux : naive_C_Rules.Spec generate_new_constr_sig :=
  fun F =>
ALL B : Type,
ALL (c1: Constraint),
ALL (c2: Constraint),
ALL (c: (Constraint -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32],  * struct "__mpz_struct")%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Constraint B) ((generate_new_constr_prog (cur_num) (c1) (c2))) (c)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) retval =>
  (EX (c3: Constraint) ,
  “ (retval <> 0) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf Constraint (@ MonadErr.M  unit B)) (c) (c3)) X ) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array retval (num + 1 ) c3 )))
  F.

Definition generate_new_constr_high_level_spec : naive_C_Rules.Spec generate_new_constr_sig :=
  fun F =>
ALL (c1: Constraint),
ALL (c2: Constraint),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32],  * struct "__mpz_struct")%ctype
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) =>
  (“ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ ((coef_Znth (cur_num) (c1) (0)) > 0) ”
  &&  “ ((coef_Znth (cur_num) (c2) (0)) < 0) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )))
  (fun '((_ as r1), ((_ as r2), ((_ as num), (_ as cur_num)))) retval =>
  (EX (c3: Constraint) ,
  “ (retval <> 0) ”
  &&  “ (generate_new_constraint cur_num c1 c2 c3 ) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array retval (num + 1 ) c3 )))
  F.

Definition eliminate_sig : FuncSig := ([ * struct "InequList"; i32], void)%ctype.

Definition eliminate_low_level_spec : naive_C_Rules.Spec eliminate_sig :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Constraint)),
ALL (X: (BP -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ * struct "InequList"; i32], void)%ctype
  (fun '((_ as r), (_ as num)) =>
  (“ ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit BP) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ BP) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
  F.

Definition eliminate_low_level_spec_aux_with_rel : naive_C_Rules.Spec eliminate_sig :=
  fun F =>
ALL B : Type,
ALL (n: Z),
ALL (l: (@list Constraint)),
ALL (c: (BP -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ * struct "InequList"; i32], void)%ctype
  (fun '((_ as r), (_ as num)) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ BP B) ((eliminate_prog (num) (l))) (c)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit B)) (c) (b)) X ) ”
  &&  “ (eliminate_xn num l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
  F.

Definition eliminate_low_level_spec_aux : naive_C_Rules.Spec eliminate_sig :=
  fun F =>
ALL B : Type,
ALL (n: Z),
ALL (l: (@list Constraint)),
ALL (c: (BP -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (BP0: Z),
HoareFun ([ * struct "InequList"; i32], void)%ctype
  (fun '((_ as r), (_ as num)) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ BP B) ((eliminate_prog (num) (l))) (c)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |->_)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit B)) (c) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
  F.

Definition eliminate_high_level_spec : naive_C_Rules.Spec eliminate_sig :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Constraint)),
ALL (BP0: Z),
HoareFun ([ * struct "InequList"; i32], void)%ctype
  (fun '((_ as r), (_ as num)) =>
  (“ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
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
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&(((RE_const (BP0) (FET_struct "BoundPair"))) ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
  F.

End NamedFunctionSpecs.
