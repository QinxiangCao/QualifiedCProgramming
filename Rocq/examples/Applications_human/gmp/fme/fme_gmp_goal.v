From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.fme.fme_gmp_lib.
Local Open Scope monad.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.fme Require Import fme_gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.fme Require Import fme_gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.fme Require Import safeexec_fme_gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.fme Require Import safeexec_fme_gmp_strategy_proof.

Module Specs.
Module lia_deduction.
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (retval = 1) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (0) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))))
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (retval = 1) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * (@list Constraint)) (@ MonadErr.M  unit B)) (c) ((makepair (1) (l2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * (@list Constraint)) (@ MonadErr.M  unit B)) (c) ((makepair (0) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))))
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (BP0_2: Z) ,
  “ (retval = 1) ”
  &&  “ (UNSAT l1 ) ”
  &&  ((pr) # Ptr  |-> p2)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2: (@list Constraint))  (BP0_3: Z) ,
  “ (retval = 0) ”
  &&  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_3)
  **  ((&((BP0_3)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_3)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_3)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))))
  F.
End lia_deduction.
Module real_shadow.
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)))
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit B)) (c) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)))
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)))
  F.
End real_shadow.
Module generate_new_constraint_list.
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
End generate_new_constraint_list.
Module generate_new_constr.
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
End generate_new_constr.
Module eliminate.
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit BP) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ BP) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit B)) (c) (b)) X ) ”
  &&  “ (eliminate_xn num l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit B)) (c) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ (eliminate_xn num l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (InequList_nth_pos num up ) ”
  &&  “ (InequList_nth_neg num lo ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
  F.
End eliminate.
Module free_InequList.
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
End free_InequList.
Module ConsInequList.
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
End ConsInequList.
Module NilInequList.
Definition default : naive_C_Rules.Spec ([],  * struct "InequList")%ctype :=
  fun F =>
HoareFun ([],  * struct "InequList")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval = 0) ”
  &&  emp))
  F.
End NilInequList.
Module mpz_addmul.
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
End mpz_addmul.
Module mpz_mul.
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
End mpz_mul.
Module mpz_divexact.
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
End mpz_divexact.
Module mpz_gcd.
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
End mpz_gcd.
Module mpz_neg.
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
End mpz_neg.
Module mpz_set.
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
End mpz_set.
Module mpz_sgn.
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
End mpz_sgn.
Module mpz_clear.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun r =>
  ((store_Z r n )))
  (fun r (_ : unit) =>
  (EX (size: Z)  (cap: Z)  (ptr: Z) ,
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  F.
End mpz_clear.
Module mpz_init.
Definition abs : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  (fun x (_ : unit) =>
  ((store_Z x 0 )))
  F.
End mpz_init.
Module free_mpz_struct.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (ptr: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End free_mpz_struct.
Module malloc_mpz_struct.
Definition default : naive_C_Rules.Spec ([],  * struct "__mpz_struct")%ctype :=
  fun F =>
HoareFun ([],  * struct "__mpz_struct")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  F.
End malloc_mpz_struct.
Module free_coef_array.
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
End free_coef_array.
Module free_list_cell.
Definition default : naive_C_Rules.Spec ([ * struct "InequList"], void)%ctype :=
  fun F =>
ALL (p_coef: Z),
ALL (p_next: Z),
HoareFun ([ * struct "InequList"], void)%ctype
  (fun p =>
  (((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> p_coef)
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> p_next)))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End free_list_cell.
Module malloc_coef_array.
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
End malloc_coef_array.
Module malloc_InequList.
Definition default : naive_C_Rules.Spec ([],  * struct "InequList")%ctype :=
  fun F =>
HoareFun ([],  * struct "InequList")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "InequList" ->ₛ "coef")) # Ptr  |->_)
  **  ((&((retval)  # "InequList" ->ₛ "next")) # Ptr  |->_)))
  F.
End malloc_InequList.
End Specs.

Module FnPtrSpec.
Module lia_deduction.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "lia_deduction" ) ) Specs.lia_deduction.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "lia_deduction" ) ) Specs.lia_deduction.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "lia_deduction" ) ) Specs.lia_deduction.high_level_spec.
End lia_deduction.
Module real_shadow.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "real_shadow" ) ) Specs.real_shadow.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "real_shadow" ) ) Specs.real_shadow.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "real_shadow" ) ) Specs.real_shadow.high_level_spec.
End real_shadow.
Module generate_new_constraint_list.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "generate_new_constraint_list" ) ) Specs.generate_new_constraint_list.low_level_spec.
Definition low_level_spec_aux_with_rel : Assertion :=
  func_ptr_spec ( &( "generate_new_constraint_list" ) ) Specs.generate_new_constraint_list.low_level_spec_aux_with_rel.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "generate_new_constraint_list" ) ) Specs.generate_new_constraint_list.high_level_spec.
End generate_new_constraint_list.
Module generate_new_constr.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "generate_new_constr" ) ) Specs.generate_new_constr.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "generate_new_constr" ) ) Specs.generate_new_constr.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "generate_new_constr" ) ) Specs.generate_new_constr.high_level_spec.
End generate_new_constr.
Module eliminate.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "eliminate" ) ) Specs.eliminate.low_level_spec.
Definition low_level_spec_aux_with_rel : Assertion :=
  func_ptr_spec ( &( "eliminate" ) ) Specs.eliminate.low_level_spec_aux_with_rel.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "eliminate" ) ) Specs.eliminate.low_level_spec_aux.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "eliminate" ) ) Specs.eliminate.high_level_spec.
End eliminate.
Module free_InequList.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_InequList" ) ) Specs.free_InequList.default.
End free_InequList.
Module ConsInequList.
Definition default : Assertion :=
  func_ptr_spec ( &( "ConsInequList" ) ) Specs.ConsInequList.default.
End ConsInequList.
Module NilInequList.
Definition default : Assertion :=
  func_ptr_spec ( &( "NilInequList" ) ) Specs.NilInequList.default.
End NilInequList.
Module mpz_addmul.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_addmul" ) ) Specs.mpz_addmul.default.
End mpz_addmul.
Module mpz_mul.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_mul" ) ) Specs.mpz_mul.neq.
End mpz_mul.
Module mpz_divexact.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_divexact" ) ) Specs.mpz_divexact.default.
End mpz_divexact.
Module mpz_gcd.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_gcd" ) ) Specs.mpz_gcd.default.
End mpz_gcd.
Module mpz_neg.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_neg" ) ) Specs.mpz_neg.neq.
End mpz_neg.
Module mpz_set.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End mpz_set.
Module mpz_sgn.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_sgn" ) ) Specs.mpz_sgn.default.
End mpz_sgn.
Module mpz_clear.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End mpz_clear.
Module mpz_init.
Definition abs : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.abs.
End mpz_init.
Module free_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_mpz_struct" ) ) Specs.free_mpz_struct.default.
End free_mpz_struct.
Module malloc_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mpz_struct" ) ) Specs.malloc_mpz_struct.default.
End malloc_mpz_struct.
Module free_coef_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_coef_array" ) ) Specs.free_coef_array.default.
End free_coef_array.
Module free_list_cell.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_cell" ) ) Specs.free_list_cell.default.
End free_list_cell.
Module malloc_coef_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_coef_array" ) ) Specs.malloc_coef_array.default.
End malloc_coef_array.
Module malloc_InequList.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_InequList" ) ) Specs.malloc_InequList.default.
End malloc_InequList.
End FnPtrSpec.

(*----- Function NilInequList -----*)

Definition NilInequList_safety_wit_1 :=
  TT && emp 
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition NilInequList_return_wit_1 :=
  TT && emp 
|--
  “ (0 = 0) ”
  &&  emp
.

(*----- Function ConsInequList -----*)

Definition ConsInequList_return_wit_1 :=
forall (n: Z) (c0: Constraint) (l0: (@list Constraint)) (c: Z) (l: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (c <> 0)),
  ((&((retval)  # "InequList" ->ₛ "coef")) # Ptr  |-> c)
  **  ((&((retval)  # "InequList" ->ₛ "next")) # Ptr  |-> l)
  **  (mpz_coef_array c n c0 )
  **  (InequList l n l0 )
|--
  “ (retval <> 0) ”
  &&  (InequList retval n ((@cons Constraint) (c0) (l0)) )
.

Definition ConsInequList_partial_solve_wit_1 :=
forall (n: Z) (c0: Constraint) (l0: (@list Constraint)) (c: Z) (l: Z)  (PreH1 : (c <> 0)),
  (mpz_coef_array c n c0 )
  **  (InequList l n l0 )
|--
  “ (c <> 0) ”
  &&  (mpz_coef_array c n c0 )
  **  (InequList l n l0 )
.

(*----- Function free_InequList -----*)

Definition free_InequList_safety_wit_1 :=
forall (n: Z) (l: (@list Constraint)) (p: Z) ,
  ((( &( "p" ) )) # Ptr  |-> p)
  **  (InequList p n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition free_InequList_safety_wit_2 :=
forall (n: Z) (l: (@list Constraint)) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (h <> 0)) (PreH2 : (l = ((@cons Constraint) (x) (l0)))) (PreH3 : (p <> 0)),
  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y n l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (mpz_coef_array h n x )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition free_InequList_safety_wit_3 :=
forall (n: Z) (l: (@list Constraint)) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (h = 0)) (PreH2 : (h <> 0)) (PreH3 : (l = ((@cons Constraint) (x) (l0)))) (PreH4 : (p <> 0)),
  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y n l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (mpz_coef_array h n x )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ False ”
.

Definition free_InequList_safety_wit_4 :=
forall (n: Z) (l: (@list Constraint)) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (h <> 0)) (PreH2 : (h <> 0)) (PreH3 : (l = ((@cons Constraint) (x) (l0)))) (PreH4 : (p <> 0)),
  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y n l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition free_InequList_return_wit_1 :=
(
forall (n: Z) (l: (@list Constraint)) (p: Z)  (PreH1 : (p = 0)),
  (InequList p n l )
|--
  TT && emp 
) \/
(
forall (n: Z) (l: (@list Constraint)) (p: Z)  (PreH1 : (p = 0)),
  (InequList p n l )
|--
  TT && emp 
).

Definition free_InequList_return_wit_1_split_goal_spatial :=
forall (n: Z) (l: (@list Constraint)) (p: Z)  (PreH1 : (p = 0)),
  (InequList p n l )
|--
  TT && emp 
.

Definition free_InequList_return_wit_2 :=
forall (l: (@list Constraint)) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (y <> 0)) (PreH2 : (h <> 0)) (PreH3 : (h <> 0)) (PreH4 : (l = ((@cons Constraint) (x) (l0)))) (PreH5 : (p <> 0)),
  TT && emp 
|--
  TT && emp 
.

Definition free_InequList_return_wit_3 :=
(
forall (n: Z) (l: (@list Constraint)) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (y = 0)) (PreH2 : (h <> 0)) (PreH3 : (h <> 0)) (PreH4 : (l = ((@cons Constraint) (x) (l0)))) (PreH5 : (p <> 0)),
  (InequList y n l0 )
|--
  TT && emp 
) \/
(
forall (n: Z) (l: (@list Constraint)) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (y = 0)) (PreH2 : (h <> 0)) (PreH3 : (h <> 0)) (PreH4 : (l = ((@cons Constraint) (x) (l0)))) (PreH5 : (p <> 0)),
  (InequList y n l0 )
|--
  TT && emp 
).

Definition free_InequList_return_wit_3_split_goal_spatial :=
forall (n: Z) (l: (@list Constraint)) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (y = 0)) (PreH2 : (h <> 0)) (PreH3 : (h <> 0)) (PreH4 : (l = ((@cons Constraint) (x) (l0)))) (PreH5 : (p <> 0)),
  (InequList y n l0 )
|--
  TT && emp 
.

Definition free_InequList_partial_solve_wit_1 :=
forall (n: Z) (l: (@list Constraint)) (p: Z)  (PreH1 : (p <> 0)),
  (InequList p n l )
|--
  EX (x: Constraint)  (l0: (@list Constraint))  (y: Z)  (h: Z) ,
  “ (h <> 0) ”
  &&  “ (l = ((@cons Constraint) (x) (l0))) ”
  &&  “ (p <> 0) ”
  &&  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y n l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (mpz_coef_array h n x )
.

Definition free_InequList_partial_solve_wit_2 :=
forall (n: Z) (l: (@list Constraint)) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (h <> 0)) (PreH2 : (h <> 0)) (PreH3 : (l = ((@cons Constraint) (x) (l0)))) (PreH4 : (p <> 0)),
  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y n l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (mpz_coef_array h n x )
|--
  “ (h <> 0) ”
  &&  “ (h <> 0) ”
  &&  “ (l = ((@cons Constraint) (x) (l0))) ”
  &&  “ (p <> 0) ”
  &&  (mpz_coef_array h n x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y n l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
.

Definition free_InequList_partial_solve_wit_3 :=
forall (n: Z) (l: (@list Constraint)) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (y <> 0)) (PreH2 : (h <> 0)) (PreH3 : (h <> 0)) (PreH4 : (l = ((@cons Constraint) (x) (l0)))) (PreH5 : (p <> 0)),
  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y n l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
|--
  “ (y <> 0) ”
  &&  “ (h <> 0) ”
  &&  “ (h <> 0) ”
  &&  “ (l = ((@cons Constraint) (x) (l0))) ”
  &&  “ (p <> 0) ”
  &&  (InequList y n l0 )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
.

Definition free_InequList_partial_solve_wit_4 :=
forall (l: (@list Constraint)) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (y <> 0)) (PreH2 : (h <> 0)) (PreH3 : (h <> 0)) (PreH4 : (l = ((@cons Constraint) (x) (l0)))) (PreH5 : (p <> 0)),
  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
|--
  “ (y <> 0) ”
  &&  “ (h <> 0) ”
  &&  “ (h <> 0) ”
  &&  “ (l = ((@cons Constraint) (x) (l0))) ”
  &&  “ (p <> 0) ”
  &&  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
.

Definition free_InequList_partial_solve_wit_5 :=
forall (n: Z) (l: (@list Constraint)) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (y = 0)) (PreH2 : (h <> 0)) (PreH3 : (h <> 0)) (PreH4 : (l = ((@cons Constraint) (x) (l0)))) (PreH5 : (p <> 0)),
  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y n l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
|--
  “ (y = 0) ”
  &&  “ (h <> 0) ”
  &&  “ (h <> 0) ”
  &&  “ (l = ((@cons Constraint) (x) (l0))) ”
  &&  “ (p <> 0) ”
  &&  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
.

(*----- Function eliminate -----*)

Definition eliminate_safety_wit_1 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z)  (PreH1 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH2 : (form_BP up lo re b )) (PreH3 : (1 <= num)) (PreH4 : (num < n)),
  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  (InequList upper n up )
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  (InequList lower n lo )
  **  ((( &( "remain" ) )) # Ptr  |-> remain)
  **  (InequList remain n re )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (InequList cur n todo )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eliminate_safety_wit_2 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : ((coef_Znth (num) (x) (0)) < 0)) (PreH2 : (retval = (-1))) (PreH3 : (h <> 0)) (PreH4 : (todo = ((@cons Constraint) (x) (l0)))) (PreH5 : (cur <> 0)) (PreH6 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH7 : (form_BP up lo re b )) (PreH8 : (1 <= num)) (PreH9 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  (InequList upper n up )
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  (InequList lower n lo )
  **  ((( &( "remain" ) )) # Ptr  |-> remain)
  **  (InequList remain n re )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eliminate_safety_wit_3 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : ((coef_Znth (num) (x) (0)) = 0)) (PreH2 : (retval = 0)) (PreH3 : (h <> 0)) (PreH4 : (todo = ((@cons Constraint) (x) (l0)))) (PreH5 : (cur <> 0)) (PreH6 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH7 : (form_BP up lo re b )) (PreH8 : (1 <= num)) (PreH9 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  (InequList upper n up )
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  (InequList lower n lo )
  **  ((( &( "remain" ) )) # Ptr  |-> remain)
  **  (InequList remain n re )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eliminate_safety_wit_4 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : ((coef_Znth (num) (x) (0)) > 0)) (PreH2 : (retval = 1)) (PreH3 : (h <> 0)) (PreH4 : (todo = ((@cons Constraint) (x) (l0)))) (PreH5 : (cur <> 0)) (PreH6 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH7 : (form_BP up lo re b )) (PreH8 : (1 <= num)) (PreH9 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  (InequList upper n up )
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  (InequList lower n lo )
  **  ((( &( "remain" ) )) # Ptr  |-> remain)
  **  (InequList remain n re )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eliminate_safety_wit_5 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((coef_Znth (num) (x) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (h <> 0)) (PreH5 : (todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (cur <> 0)) (PreH7 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH8 : (form_BP up lo re b )) (PreH9 : (1 <= num)) (PreH10 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  (InequList upper n up )
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  (InequList lower n lo )
  **  ((( &( "remain" ) )) # Ptr  |-> remain)
  **  (InequList remain n re )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ False ”
.

Definition eliminate_safety_wit_6 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((coef_Znth (num) (x) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (h <> 0)) (PreH5 : (todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (cur <> 0)) (PreH7 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH8 : (form_BP up lo re b )) (PreH9 : (1 <= num)) (PreH10 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  (InequList upper n up )
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  (InequList lower n lo )
  **  ((( &( "remain" ) )) # Ptr  |-> remain)
  **  (InequList remain n re )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ False ”
.

Definition eliminate_safety_wit_7 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((coef_Znth (num) (x) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (h <> 0)) (PreH5 : (todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (cur <> 0)) (PreH7 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH8 : (form_BP up lo re b )) (PreH9 : (1 <= num)) (PreH10 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  (InequList upper n up )
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  (InequList lower n lo )
  **  ((( &( "remain" ) )) # Ptr  |-> remain)
  **  (InequList remain n re )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ False ”
.

Definition eliminate_safety_wit_8 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((coef_Znth (num) (x) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (h <> 0)) (PreH5 : (todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (cur <> 0)) (PreH7 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH8 : (form_BP up lo re b )) (PreH9 : (1 <= num)) (PreH10 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  (InequList upper n up )
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  (InequList lower n lo )
  **  ((( &( "remain" ) )) # Ptr  |-> remain)
  **  (InequList remain n re )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eliminate_safety_wit_9 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((coef_Znth (num) (x) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (h <> 0)) (PreH5 : (todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (cur <> 0)) (PreH7 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH8 : (form_BP up lo re b )) (PreH9 : (1 <= num)) (PreH10 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  (InequList upper n up )
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  (InequList lower n lo )
  **  ((( &( "remain" ) )) # Ptr  |-> remain)
  **  (InequList remain n re )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eliminate_safety_wit_10 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval <> 0)) (PreH3 : ((coef_Znth (num) (x) (0)) < 0)) (PreH4 : (retval = (-1))) (PreH5 : (h <> 0)) (PreH6 : (todo = ((@cons Constraint) (x) (l0)))) (PreH7 : (cur <> 0)) (PreH8 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH9 : (form_BP up lo re b )) (PreH10 : (1 <= num)) (PreH11 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  (InequList upper n up )
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  (InequList lower n lo )
  **  ((( &( "remain" ) )) # Ptr  |-> remain)
  **  (InequList remain n re )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ False ”
.

Definition eliminate_safety_wit_11 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (retval <> 0)) (PreH3 : ((coef_Znth (num) (x) (0)) > 0)) (PreH4 : (retval = 1)) (PreH5 : (h <> 0)) (PreH6 : (todo = ((@cons Constraint) (x) (l0)))) (PreH7 : (cur <> 0)) (PreH8 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH9 : (form_BP up lo re b )) (PreH10 : (1 <= num)) (PreH11 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  (InequList upper n up )
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  (InequList lower n lo )
  **  ((( &( "remain" ) )) # Ptr  |-> remain)
  **  (InequList remain n re )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ False ”
.

Definition eliminate_entail_wit_1 :=
(
forall (n: Z) (l: (@list Constraint)) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (retval = 0)) (PreH4 : ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l)) X )) (PreH5 : (1 <= num)) (PreH6 : (num < n)) (PreH7 : (BP0 <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )
|--
  EX (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (todo: (@list Constraint))  (b: BP) ,
  “ ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList retval n up )
  **  (InequList retval_2 n lo )
  **  (InequList retval_3 n re )
  **  (InequList r n todo )
) \/
(
forall (n: Z) (l: (@list Constraint)) (BP0: Z) (num: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (retval = 0)) (PreH4 : (1 <= num)) (PreH5 : (num < n)) (PreH6 : (BP0 <> 0)),
  TT && emp 
|--
  EX (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (b: BP) ,
  “ ((@equiv (@ MonadErr.M  unit BP) _) (eliminate_prog (num) (l)) (eliminate_from (num) (l) (b)) ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  (InequList retval n up )
  **  (InequList retval_2 n lo )
  **  (InequList retval_3 n re )
).

Definition eliminate_entail_wit_2_1 :=
(
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval <> 0)) (PreH3 : ((coef_Znth (num) (x) (0)) > 0)) (PreH4 : (retval = 1)) (PreH5 : (h <> 0)) (PreH6 : (todo = ((@cons Constraint) (x) (l0)))) (PreH7 : (cur <> 0)) (PreH8 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH9 : (form_BP up lo re b )) (PreH10 : (1 <= num)) (PreH11 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> upper)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList upper n up )
  **  (InequList lower n lo )
  **  (InequList remain n re )
|--
  EX (up_2: (@list Constraint))  (lo_2: (@list Constraint))  (re_2: (@list Constraint))  (todo_2: (@list Constraint))  (b_2: BP) ,
  “ ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo_2) (b_2)) X ) ”
  &&  “ (form_BP up_2 lo_2 re_2 b_2 ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList cur n up_2 )
  **  (InequList lower n lo_2 )
  **  (InequList remain n re_2 )
  **  (InequList y n todo_2 )
) \/
(
forall (n: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (h: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (retval <> 0)) (PreH3 : ((coef_Znth (num) (x) (0)) > 0)) (PreH4 : (retval = 1)) (PreH5 : (h <> 0)) (PreH6 : (todo = ((@cons Constraint) (x) (l0)))) (PreH7 : (cur <> 0)) (PreH8 : (form_BP up lo re b )) (PreH9 : (1 <= num)) (PreH10 : (num < n)),
  TT && emp 
|--
  EX (b_2: BP) ,
  “ ((@equiv (@ MonadErr.M  unit BP) _) (eliminate_from (num) (((@cons Constraint) (x) (l0))) (b)) (eliminate_from (num) (l0) (b_2)) ) ”
  &&  “ (form_BP ((@cons Constraint) (x) (up)) lo re b_2 ) ”
  &&  emp
).

Definition eliminate_entail_wit_2_2 :=
(
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (retval <> 0)) (PreH3 : ((coef_Znth (num) (x) (0)) < 0)) (PreH4 : (retval = (-1))) (PreH5 : (h <> 0)) (PreH6 : (todo = ((@cons Constraint) (x) (l0)))) (PreH7 : (cur <> 0)) (PreH8 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH9 : (form_BP up lo re b )) (PreH10 : (1 <= num)) (PreH11 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> lower)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList upper n up )
  **  (InequList lower n lo )
  **  (InequList remain n re )
|--
  EX (up_2: (@list Constraint))  (lo_2: (@list Constraint))  (re_2: (@list Constraint))  (todo_2: (@list Constraint))  (b_2: BP) ,
  “ ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo_2) (b_2)) X ) ”
  &&  “ (form_BP up_2 lo_2 re_2 b_2 ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList upper n up_2 )
  **  (InequList cur n lo_2 )
  **  (InequList remain n re_2 )
  **  (InequList y n todo_2 )
) \/
(
forall (n: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (h: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (retval <> 0)) (PreH3 : ((coef_Znth (num) (x) (0)) < 0)) (PreH4 : (retval = (-1))) (PreH5 : (h <> 0)) (PreH6 : (todo = ((@cons Constraint) (x) (l0)))) (PreH7 : (cur <> 0)) (PreH8 : (form_BP up lo re b )) (PreH9 : (1 <= num)) (PreH10 : (num < n)),
  TT && emp 
|--
  EX (b_2: BP) ,
  “ ((@equiv (@ MonadErr.M  unit BP) _) (eliminate_from (num) (((@cons Constraint) (x) (l0))) (b)) (eliminate_from (num) (l0) (b_2)) ) ”
  &&  “ (form_BP up ((@cons Constraint) (x) (lo)) re b_2 ) ”
  &&  emp
).

Definition eliminate_entail_wit_2_3 :=
(
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((coef_Znth (num) (x) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (h <> 0)) (PreH5 : (todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (cur <> 0)) (PreH7 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH8 : (form_BP up lo re b )) (PreH9 : (1 <= num)) (PreH10 : (num < n)),
  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> remain)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |-> y)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList upper n up )
  **  (InequList lower n lo )
  **  (InequList remain n re )
|--
  EX (up_2: (@list Constraint))  (lo_2: (@list Constraint))  (re_2: (@list Constraint))  (todo_2: (@list Constraint))  (b_2: BP) ,
  “ ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo_2) (b_2)) X ) ”
  &&  “ (form_BP up_2 lo_2 re_2 b_2 ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "cur_next" ) )) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList upper n up_2 )
  **  (InequList lower n lo_2 )
  **  (InequList cur n re_2 )
  **  (InequList y n todo_2 )
) \/
(
forall (n: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (h: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((coef_Znth (num) (x) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (h <> 0)) (PreH5 : (todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (cur <> 0)) (PreH7 : (form_BP up lo re b )) (PreH8 : (1 <= num)) (PreH9 : (num < n)),
  TT && emp 
|--
  EX (b_2: BP) ,
  “ ((@equiv (@ MonadErr.M  unit BP) _) (eliminate_from (num) (((@cons Constraint) (x) (l0))) (b)) (eliminate_from (num) (l0) (b_2)) ) ”
  &&  “ (form_BP up lo ((@cons Constraint) (x) (re)) b_2 ) ”
  &&  emp
).

Definition eliminate_return_wit_1 :=
(
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z)  (PreH1 : (cur = 0)) (PreH2 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH3 : (form_BP up lo re b )) (PreH4 : (1 <= num)) (PreH5 : (num < n)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> remain)
  **  (InequList upper n up )
  **  (InequList lower n lo )
  **  (InequList remain n re )
  **  (InequList cur n todo )
|--
  EX (b_2: BP)  (up_2: (@list Constraint))  (lo_2: (@list Constraint))  (re_2: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit BP) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ BP) (b_2)) X ) ”
  &&  “ (form_BP up_2 lo_2 re_2 b_2 ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up_2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo_2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re_2 )
) \/
(
forall (n: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (cur: Z)  (PreH1 : (cur = 0)) (PreH2 : (form_BP up lo re b )) (PreH3 : (1 <= num)) (PreH4 : (num < n)),
  (InequList cur n todo )
|--
  EX (b_2: BP) ,
  “ ((@equiv (@ MonadErr.M  unit BP) _) (eliminate_from (num) (todo) (b)) ((@Monad.ret ( MonadErr.M  unit) _ BP) (b_2)) ) ”
  &&  “ (form_BP up lo re b_2 ) ”
  &&  emp
).

Definition eliminate_partial_solve_wit_1 :=
forall (n: Z) (l: (@list Constraint)) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z)  (PreH1 : ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l)) X )) (PreH2 : (1 <= num)) (PreH3 : (num < n)) (PreH4 : (BP0 <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )
|--
  “ ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )
.

Definition eliminate_partial_solve_wit_2 :=
forall (n: Z) (l: (@list Constraint)) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l)) X )) (PreH3 : (1 <= num)) (PreH4 : (num < n)) (PreH5 : (BP0 <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )
|--
  “ (retval = 0) ”
  &&  “ ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )
.

Definition eliminate_partial_solve_wit_3 :=
forall (n: Z) (l: (@list Constraint)) (X: (BP -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (retval = 0)) (PreH3 : ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l)) X )) (PreH4 : (1 <= num)) (PreH5 : (num < n)) (PreH6 : (BP0 <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )
|--
  “ (retval_2 = 0) ”
  &&  “ (retval = 0) ”
  &&  “ ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )
.

Definition eliminate_partial_solve_wit_4 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z)  (PreH1 : (cur <> 0)) (PreH2 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH3 : (form_BP up lo re b )) (PreH4 : (1 <= num)) (PreH5 : (num < n)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList upper n up )
  **  (InequList lower n lo )
  **  (InequList remain n re )
  **  (InequList cur n todo )
|--
  EX (x: Constraint)  (l0: (@list Constraint))  (y: Z)  (h: Z) ,
  “ (h <> 0) ”
  &&  “ (todo = ((@cons Constraint) (x) (l0))) ”
  &&  “ (cur <> 0) ”
  &&  “ ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList upper n up )
  **  (InequList lower n lo )
  **  (InequList remain n re )
.

Definition eliminate_partial_solve_wit_5 :=
forall (n: Z) (X: (BP -> (unit -> Prop))) (BP0: Z) (num: Z) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (todo: (@list Constraint)) (b: BP) (upper: Z) (lower: Z) (remain: Z) (cur: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (h <> 0)) (PreH2 : (todo = ((@cons Constraint) (x) (l0)))) (PreH3 : (cur <> 0)) (PreH4 : ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X )) (PreH5 : (form_BP up lo re b )) (PreH6 : (1 <= num)) (PreH7 : (num < n)),
  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  (mpz_coef_array h n x )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList upper n up )
  **  (InequList lower n lo )
  **  (InequList remain n re )
|--
  “ (h <> 0) ”
  &&  “ (todo = ((@cons Constraint) (x) (l0))) ”
  &&  “ (cur <> 0) ”
  &&  “ ((@safeExec unit BP) (@ATrue unit) (eliminate_from (num) (todo) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  (store_Z (h + (num * sizeof( "__mpz_struct" ))) (coef_Znth (num) (x) (0)) )
  **  (mpz_coef_array_missing_i_rec h num 0 n x )
  **  ((&((cur)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  ((&((cur)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList upper n up )
  **  (InequList lower n lo )
  **  (InequList remain n re )
.

(*----- Function generate_new_constr -----*)

Definition generate_new_constr_safety_wit_1 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_5 ((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_6)
  **  ((( &( "m2" ) )) # Ptr  |-> retval_5)
  **  ((( &( "m1" ) )) # Ptr  |-> retval_4)
  **  ((( &( "gcd_val" ) )) # Ptr  |-> retval_3)
  **  ((( &( "bn" ) )) # Ptr  |-> retval_2)
  **  ((( &( "an" ) )) # Ptr  |-> retval)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
|--
  “ ((num + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (num + 1 )) ”
.

Definition generate_new_constr_safety_wit_2 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_5 ((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_6)
  **  ((( &( "m2" ) )) # Ptr  |-> retval_5)
  **  ((( &( "m1" ) )) # Ptr  |-> retval_4)
  **  ((( &( "gcd_val" ) )) # Ptr  |-> retval_3)
  **  ((( &( "bn" ) )) # Ptr  |-> retval_2)
  **  ((( &( "an" ) )) # Ptr  |-> retval)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition generate_new_constr_safety_wit_3 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (l: Constraint)  (PreH1 : (retval_7 <> 0)) (PreH2 : ((coef_Zlength (l)) = (num + 1 ))) (PreH3 : (retval_6 <> 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval <> 0)) (PreH9 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH10 : (1 <= cur_num)) (PreH11 : (cur_num < (num + 1 ))) (PreH12 : (num <= (INT_MAX - 1 ))) (PreH13 : (r1 <> 0)) (PreH14 : (r2 <> 0)),
  (mpz_coef_array retval_7 (num + 1 ) l )
  **  (store_Z retval_5 ((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |-> retval_7)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_6)
  **  ((( &( "m2" ) )) # Ptr  |-> retval_5)
  **  ((( &( "m1" ) )) # Ptr  |-> retval_4)
  **  ((( &( "gcd_val" ) )) # Ptr  |-> retval_3)
  **  ((( &( "bn" ) )) # Ptr  |-> retval_2)
  **  ((( &( "an" ) )) # Ptr  |-> retval)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition generate_new_constr_safety_wit_4 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (i: Z) (res: Z) (an: Z) (bn: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z)  (PreH1 : (i <= num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (store_Z (res + (i * sizeof( "__mpz_struct" ))) ((((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (coef_Znth (((@Zlength Z) (prefix))) (c1) (0)) ) + (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd (an_v) (bn_v)) ) * (coef_Znth (((@Zlength Z) (prefix))) (c2) (0)) ) ) )
  **  (store_Z tmp ((((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (coef_Znth (((@Zlength Z) (prefix))) (c1) (0)) ) + (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd (an_v) (bn_v)) ) * (coef_Znth (((@Zlength Z) (prefix))) (c2) (0)) ) ) )
  **  (mpz_coef_array_missing_i_rec res i 0 (num + 1 ) c3 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (store_Z m2 (an_v ÷ g_v ) )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z m1 (bn_v ÷ g_v ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "an" ) )) # Ptr  |-> an)
  **  (store_Z an an_v )
  **  ((( &( "bn" ) )) # Ptr  |-> bn)
  **  (store_Z bn bn_v )
  **  ((( &( "gcd_val" ) )) # Ptr  |-> gcd_val)
  **  (store_Z gcd_val g_v )
  **  ((( &( "m1" ) )) # Ptr  |-> m1)
  **  ((( &( "m2" ) )) # Ptr  |-> m2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition generate_new_constr_safety_wit_5 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (i: Z) (res: Z) (an: Z) (bn: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z)  (PreH1 : (i <= num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (store_Z (res + (i * sizeof( "__mpz_struct" ))) ((((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (coef_Znth (((@Zlength Z) (prefix))) (c1) (0)) ) + (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd (an_v) (bn_v)) ) * (coef_Znth (((@Zlength Z) (prefix))) (c2) (0)) ) ) )
  **  (store_Z tmp ((((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (coef_Znth (((@Zlength Z) (prefix))) (c1) (0)) ) + (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd (an_v) (bn_v)) ) * (coef_Znth (((@Zlength Z) (prefix))) (c2) (0)) ) ) )
  **  (mpz_coef_array_missing_i_rec res i 0 (num + 1 ) c3 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (store_Z m2 (an_v ÷ g_v ) )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z m1 (bn_v ÷ g_v ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  ((( &( "an" ) )) # Ptr  |-> an)
  **  (store_Z an an_v )
  **  ((( &( "bn" ) )) # Ptr  |-> bn)
  **  (store_Z bn bn_v )
  **  ((( &( "gcd_val" ) )) # Ptr  |-> gcd_val)
  **  (store_Z gcd_val g_v )
  **  ((( &( "m1" ) )) # Ptr  |-> m1)
  **  ((( &( "m2" ) )) # Ptr  |-> m2)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition generate_new_constr_entail_wit_1 :=
(
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (l: Constraint)  (PreH1 : (retval_7 <> 0)) (PreH2 : ((coef_Zlength (l)) = (num + 1 ))) (PreH3 : (retval_6 <> 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval <> 0)) (PreH9 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH10 : (1 <= cur_num)) (PreH11 : (cur_num < (num + 1 ))) (PreH12 : (num <= (INT_MAX - 1 ))) (PreH13 : (r1 <> 0)) (PreH14 : (r2 <> 0)),
  (mpz_coef_array retval_7 (num + 1 ) l )
  **  (store_Z retval_5 ((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
|--
  EX (c3: Constraint)  (prefix: (@list Z))  (an_v: Z)  (bn_v: Z)  (g_v: Z)  (m1_v: Z)  (m2_v: Z)  (tmp_v: Z) ,
  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (0) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (num + 1 )) ”
  &&  “ (0 = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (retval_7 <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq 0 c3 (list_Constraint (prefix)) ) ”
  &&  (store_Z retval an_v )
  **  (store_Z retval_2 bn_v )
  **  (store_Z retval_3 g_v )
  **  (store_Z retval_4 m1_v )
  **  (store_Z retval_5 m2_v )
  **  (store_Z retval_6 tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array retval_7 (num + 1 ) c3 )
) \/
(
forall (c1: Constraint) (c2: Constraint) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (l: Constraint)  (PreH1 : (retval_7 <> 0)) (PreH2 : ((coef_Zlength (l)) = (num + 1 ))) (PreH3 : (retval_6 <> 0)) (PreH4 : (retval_5 <> 0)) (PreH5 : (retval_4 <> 0)) (PreH6 : (retval_3 <> 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (retval <> 0)) (PreH9 : (1 <= cur_num)) (PreH10 : (cur_num < (num + 1 ))) (PreH11 : (num <= (INT_MAX - 1 ))) (PreH12 : (r1 <> 0)) (PreH13 : (r2 <> 0)),
  TT && emp 
|--
  EX (prefix: (@list Z)) ,
  “ ((@equiv (@ MonadErr.M  unit Constraint) _) (generate_new_constr_prog (cur_num) (c1) (c2)) (generate_new_constr_from (((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) (c1) (c2) (0) (prefix)) ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (num + 1 )) ”
  &&  “ (0 = ((@Zlength Z) (prefix))) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ (coef_pre_eq 0 l (list_Constraint (prefix)) ) ”
  &&  emp
).

Definition generate_new_constr_entail_wit_2 :=
(
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (i: Z) (res: Z) (an: Z) (bn: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z)  (PreH1 : (i <= num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (store_Z (res + (i * sizeof( "__mpz_struct" ))) ((((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (coef_Znth (((@Zlength Z) (prefix))) (c1) (0)) ) + (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd (an_v) (bn_v)) ) * (coef_Znth (((@Zlength Z) (prefix))) (c2) (0)) ) ) )
  **  (store_Z tmp ((((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (coef_Znth (((@Zlength Z) (prefix))) (c1) (0)) ) + (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd (an_v) (bn_v)) ) * (coef_Znth (((@Zlength Z) (prefix))) (c2) (0)) ) ) )
  **  (mpz_coef_array_missing_i_rec res i 0 (num + 1 ) c3 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (store_Z m2 (an_v ÷ g_v ) )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z m1 (bn_v ÷ g_v ) )
  **  (store_Z an an_v )
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
|--
  EX (c3_2: Constraint)  (prefix_2: (@list Z))  (an_v_2: Z)  (bn_v_2: Z)  (g_v_2: Z)  (m1_v_2: Z)  (m2_v_2: Z)  (tmp_v: Z) ,
  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v_2) (m2_v_2) (c1) (c2) ((i + 1 )) (prefix_2)) X ) ”
  &&  “ (an_v_2 = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v_2 = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v_2 = (Zgcd (an_v_2) (bn_v_2))) ”
  &&  “ (m1_v_2 = (bn_v_2 ÷ g_v_2 )) ”
  &&  “ (m2_v_2 = (an_v_2 ÷ g_v_2 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (num + 1 )) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (prefix_2))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3_2)) = (num + 1 )) ”
  &&  “ (coef_pre_eq (i + 1 ) c3_2 (list_Constraint (prefix_2)) ) ”
  &&  (store_Z an an_v_2 )
  **  (store_Z bn bn_v_2 )
  **  (store_Z gcd_val g_v_2 )
  **  (store_Z m1 m1_v_2 )
  **  (store_Z m2 m2_v_2 )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3_2 )
) \/
(
forall (c1: Constraint) (c2: Constraint) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (i: Z) (res: Z) (an: Z) (bn: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z)  (PreH1 : (i <= num)) (PreH2 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH3 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH4 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH5 : (m1_v = (bn_v ÷ g_v ))) (PreH6 : (m2_v = (an_v ÷ g_v ))) (PreH7 : (0 <= i)) (PreH8 : (i <= (num + 1 ))) (PreH9 : (i = ((@Zlength Z) (prefix)))) (PreH10 : (1 <= cur_num)) (PreH11 : (cur_num < (num + 1 ))) (PreH12 : (num <= (INT_MAX - 1 ))) (PreH13 : (r1 <> 0)) (PreH14 : (r2 <> 0)) (PreH15 : (res <> 0)) (PreH16 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH17 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH19 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (store_Z (res + (i * sizeof( "__mpz_struct" ))) ((((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (coef_Znth (((@Zlength Z) (prefix))) (c1) (0)) ) + (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd (an_v) (bn_v)) ) * (coef_Znth (((@Zlength Z) (prefix))) (c2) (0)) ) ) )
  **  (store_Z tmp ((((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (coef_Znth (((@Zlength Z) (prefix))) (c1) (0)) ) + (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd (an_v) (bn_v)) ) * (coef_Znth (((@Zlength Z) (prefix))) (c2) (0)) ) ) )
  **  (mpz_coef_array_missing_i_rec res i 0 (num + 1 ) c3 )
  **  (store_Z m2 (an_v ÷ g_v ) )
  **  (store_Z m1 (bn_v ÷ g_v ) )
  **  (store_Z an an_v )
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
|--
  EX (c3_2: Constraint)  (prefix_2: (@list Z))  (tmp_v: Z) ,
  “ ((@equiv (@ MonadErr.M  unit Constraint) _) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) (generate_new_constr_from (((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) (c1) (c2) ((i + 1 )) (prefix_2)) ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (num + 1 )) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (prefix_2))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3_2)) = (num + 1 )) ”
  &&  “ (coef_pre_eq (i + 1 ) c3_2 (list_Constraint (prefix_2)) ) ”
  &&  (store_Z an (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z bn (-(coef_Znth (cur_num) (c2) (0))) )
  **  (store_Z gcd_val (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z m1 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z m2 ((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array res (num + 1 ) c3_2 )
).

Definition generate_new_constr_return_wit_1 :=
(
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (i: Z) (res: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  EX (c3_2: Constraint) ,
  “ (res <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Constraint) (c3_2)) X ) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3_2 )
) \/
(
forall (c1: Constraint) (c2: Constraint) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (i: Z) (res: Z)  (PreH1 : (i > num)) (PreH2 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH3 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH4 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH5 : (m1_v = (bn_v ÷ g_v ))) (PreH6 : (m2_v = (an_v ÷ g_v ))) (PreH7 : (0 <= i)) (PreH8 : (i <= (num + 1 ))) (PreH9 : (i = ((@Zlength Z) (prefix)))) (PreH10 : (1 <= cur_num)) (PreH11 : (cur_num < (num + 1 ))) (PreH12 : (num <= (INT_MAX - 1 ))) (PreH13 : (r1 <> 0)) (PreH14 : (r2 <> 0)) (PreH15 : (res <> 0)) (PreH16 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH17 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH19 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  TT && emp 
|--
  “ ((@equiv (@ MonadErr.M  unit Constraint) _) (generate_new_constr_from ((bn_v ÷ g_v )) ((an_v ÷ g_v )) (c1) (c2) (i) (prefix)) ((@Monad.ret ( MonadErr.M  unit) _ Constraint) (c3)) ) ”
  &&  emp
).

Definition generate_new_constr_return_wit_1_split_goal_1 :=
forall (c1: Constraint) (c2: Constraint) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (i: Z) (res: Z)  (PreH1 : (i > num)) (PreH2 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH3 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH4 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH5 : (m1_v = (bn_v ÷ g_v ))) (PreH6 : (m2_v = (an_v ÷ g_v ))) (PreH7 : (0 <= i)) (PreH8 : (i <= (num + 1 ))) (PreH9 : (i = ((@Zlength Z) (prefix)))) (PreH10 : (1 <= cur_num)) (PreH11 : (cur_num < (num + 1 ))) (PreH12 : (num <= (INT_MAX - 1 ))) (PreH13 : (r1 <> 0)) (PreH14 : (r2 <> 0)) (PreH15 : (res <> 0)) (PreH16 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH17 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH19 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  ((@equiv (@ MonadErr.M  unit Constraint) _) (generate_new_constr_from ((bn_v ÷ g_v )) ((an_v ÷ g_v )) (c1) (c2) (i) (prefix)) ((@Monad.ret ( MonadErr.M  unit) _ Constraint) (c3)) )
.

Definition generate_new_constr_partial_solve_wit_1 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z)  (PreH1 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH2 : (1 <= cur_num)) (PreH3 : (cur_num < (num + 1 ))) (PreH4 : (num <= (INT_MAX - 1 ))) (PreH5 : (r1 <> 0)) (PreH6 : (r2 <> 0)),
  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_2 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH3 : (1 <= cur_num)) (PreH4 : (cur_num < (num + 1 ))) (PreH5 : (num <= (INT_MAX - 1 ))) (PreH6 : (r1 <> 0)) (PreH7 : (r2 <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_3 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH4 : (1 <= cur_num)) (PreH5 : (cur_num < (num + 1 ))) (PreH6 : (num <= (INT_MAX - 1 ))) (PreH7 : (r1 <> 0)) (PreH8 : (r2 <> 0)),
  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_4 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH5 : (1 <= cur_num)) (PreH6 : (cur_num < (num + 1 ))) (PreH7 : (num <= (INT_MAX - 1 ))) (PreH8 : (r1 <> 0)) (PreH9 : (r2 <> 0)),
  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_5 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH6 : (1 <= cur_num)) (PreH7 : (cur_num < (num + 1 ))) (PreH8 : (num <= (INT_MAX - 1 ))) (PreH9 : (r1 <> 0)) (PreH10 : (r2 <> 0)),
  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_6 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (retval_5 <> 0)) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH7 : (1 <= cur_num)) (PreH8 : (cur_num < (num + 1 ))) (PreH9 : (num <= (INT_MAX - 1 ))) (PreH10 : (r1 <> 0)) (PreH11 : (r2 <> 0)),
  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_7 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_8 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval 0 )
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_9 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_10 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_11 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_5)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_12 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_6)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_13 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (store_Z retval 0 )
  **  (store_Z (r1 + (cur_num * sizeof( "__mpz_struct" ))) (coef_Znth (cur_num) (c1) (0)) )
  **  (mpz_coef_array_missing_i_rec r1 cur_num 0 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
.

Definition generate_new_constr_partial_solve_wit_14 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z (r2 + (cur_num * sizeof( "__mpz_struct" ))) (coef_Znth (cur_num) (c2) (0)) )
  **  (mpz_coef_array_missing_i_rec r2 cur_num 0 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
.

Definition generate_new_constr_partial_solve_wit_15 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (store_Z retval_3 0 )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
.

Definition generate_new_constr_partial_solve_wit_16_pure :=
(
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_6)
  **  ((( &( "m2" ) )) # Ptr  |-> retval_5)
  **  ((( &( "m1" ) )) # Ptr  |-> retval_4)
  **  ((( &( "gcd_val" ) )) # Ptr  |-> retval_3)
  **  ((( &( "bn" ) )) # Ptr  |-> retval_2)
  **  ((( &( "an" ) )) # Ptr  |-> retval)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
|--
  “ ((-(coef_Znth (cur_num) (c2) (0))) = (((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) ”
  &&  “ ((Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) <> 0) ”
) \/
(
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (cur_num <= INT_MAX)) (PreH2 : (num <= INT_MAX)) (PreH3 : (cur_num >= INT_MIN)) (PreH4 : (num >= INT_MIN)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (retval_4 <> 0)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)) (PreH11 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH12 : (1 <= cur_num)) (PreH13 : (cur_num < (num + 1 ))) (PreH14 : (num <= (INT_MAX - 1 ))) (PreH15 : (r1 <> 0)) (PreH16 : (r2 <> 0)),
  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_6)
  **  ((( &( "m2" ) )) # Ptr  |-> retval_5)
  **  ((( &( "m1" ) )) # Ptr  |-> retval_4)
  **  ((( &( "gcd_val" ) )) # Ptr  |-> retval_3)
  **  ((( &( "bn" ) )) # Ptr  |-> retval_2)
  **  ((( &( "an" ) )) # Ptr  |-> retval)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
|--
  “ ((Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) <> 0) ”
  &&  “ ((-(coef_Znth (cur_num) (c2) (0))) = (((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) ”
).

Definition generate_new_constr_partial_solve_wit_16_pure_split_goal_1 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (cur_num <= INT_MAX)) (PreH2 : (num <= INT_MAX)) (PreH3 : (cur_num >= INT_MIN)) (PreH4 : (num >= INT_MIN)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (retval_4 <> 0)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)) (PreH11 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH12 : (1 <= cur_num)) (PreH13 : (cur_num < (num + 1 ))) (PreH14 : (num <= (INT_MAX - 1 ))) (PreH15 : (r1 <> 0)) (PreH16 : (r2 <> 0)),
  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_6)
  **  ((( &( "m2" ) )) # Ptr  |-> retval_5)
  **  ((( &( "m1" ) )) # Ptr  |-> retval_4)
  **  ((( &( "gcd_val" ) )) # Ptr  |-> retval_3)
  **  ((( &( "bn" ) )) # Ptr  |-> retval_2)
  **  ((( &( "an" ) )) # Ptr  |-> retval)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
|--
  “ ((Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) <> 0) ”
.

Definition generate_new_constr_partial_solve_wit_16_pure_split_goal_2 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (cur_num <= INT_MAX)) (PreH2 : (num <= INT_MAX)) (PreH3 : (cur_num >= INT_MIN)) (PreH4 : (num >= INT_MIN)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (retval_4 <> 0)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)) (PreH11 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH12 : (1 <= cur_num)) (PreH13 : (cur_num < (num + 1 ))) (PreH14 : (num <= (INT_MAX - 1 ))) (PreH15 : (r1 <> 0)) (PreH16 : (r2 <> 0)),
  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_6)
  **  ((( &( "m2" ) )) # Ptr  |-> retval_5)
  **  ((( &( "m1" ) )) # Ptr  |-> retval_4)
  **  ((( &( "gcd_val" ) )) # Ptr  |-> retval_3)
  **  ((( &( "bn" ) )) # Ptr  |-> retval_2)
  **  ((( &( "an" ) )) # Ptr  |-> retval)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
|--
  “ ((-(coef_Znth (cur_num) (c2) (0))) = (((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) ”
.

Definition generate_new_constr_partial_solve_wit_16_aux :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  (store_Z retval_4 0 )
|--
  “ (retval_4 <> 0) ”
  &&  “ ((Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) <> 0) ”
  &&  “ ((-(coef_Znth (cur_num) (c2) (0))) = (((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (store_Z retval_4 0 )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
.

Definition generate_new_constr_partial_solve_wit_16 := generate_new_constr_partial_solve_wit_16_pure -> generate_new_constr_partial_solve_wit_16_aux.

Definition generate_new_constr_partial_solve_wit_17_pure :=
(
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_6)
  **  ((( &( "m2" ) )) # Ptr  |-> retval_5)
  **  ((( &( "m1" ) )) # Ptr  |-> retval_4)
  **  ((( &( "gcd_val" ) )) # Ptr  |-> retval_3)
  **  ((( &( "bn" ) )) # Ptr  |-> retval_2)
  **  ((( &( "an" ) )) # Ptr  |-> retval)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
|--
  “ ((coef_Znth (cur_num) (c1) (0)) = (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) ”
  &&  “ ((Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) <> 0) ”
) \/
(
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (cur_num <= INT_MAX)) (PreH2 : (num <= INT_MAX)) (PreH3 : (cur_num >= INT_MIN)) (PreH4 : (num >= INT_MIN)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (retval_4 <> 0)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)) (PreH11 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH12 : (1 <= cur_num)) (PreH13 : (cur_num < (num + 1 ))) (PreH14 : (num <= (INT_MAX - 1 ))) (PreH15 : (r1 <> 0)) (PreH16 : (r2 <> 0)),
  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_6)
  **  ((( &( "m2" ) )) # Ptr  |-> retval_5)
  **  ((( &( "m1" ) )) # Ptr  |-> retval_4)
  **  ((( &( "gcd_val" ) )) # Ptr  |-> retval_3)
  **  ((( &( "bn" ) )) # Ptr  |-> retval_2)
  **  ((( &( "an" ) )) # Ptr  |-> retval)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
|--
  “ ((Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) <> 0) ”
  &&  “ ((coef_Znth (cur_num) (c1) (0)) = (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) ”
).

Definition generate_new_constr_partial_solve_wit_17_pure_split_goal_1 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (cur_num <= INT_MAX)) (PreH2 : (num <= INT_MAX)) (PreH3 : (cur_num >= INT_MIN)) (PreH4 : (num >= INT_MIN)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (retval_4 <> 0)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)) (PreH11 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH12 : (1 <= cur_num)) (PreH13 : (cur_num < (num + 1 ))) (PreH14 : (num <= (INT_MAX - 1 ))) (PreH15 : (r1 <> 0)) (PreH16 : (r2 <> 0)),
  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_6)
  **  ((( &( "m2" ) )) # Ptr  |-> retval_5)
  **  ((( &( "m1" ) )) # Ptr  |-> retval_4)
  **  ((( &( "gcd_val" ) )) # Ptr  |-> retval_3)
  **  ((( &( "bn" ) )) # Ptr  |-> retval_2)
  **  ((( &( "an" ) )) # Ptr  |-> retval)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
|--
  “ ((Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) <> 0) ”
.

Definition generate_new_constr_partial_solve_wit_17_pure_split_goal_2 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (cur_num <= INT_MAX)) (PreH2 : (num <= INT_MAX)) (PreH3 : (cur_num >= INT_MIN)) (PreH4 : (num >= INT_MIN)) (PreH5 : (retval_6 <> 0)) (PreH6 : (retval_5 <> 0)) (PreH7 : (retval_4 <> 0)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)) (PreH11 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH12 : (1 <= cur_num)) (PreH13 : (cur_num < (num + 1 ))) (PreH14 : (num <= (INT_MAX - 1 ))) (PreH15 : (r1 <> 0)) (PreH16 : (r2 <> 0)),
  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_6)
  **  ((( &( "m2" ) )) # Ptr  |-> retval_5)
  **  ((( &( "m1" ) )) # Ptr  |-> retval_4)
  **  ((( &( "gcd_val" ) )) # Ptr  |-> retval_3)
  **  ((( &( "bn" ) )) # Ptr  |-> retval_2)
  **  ((( &( "an" ) )) # Ptr  |-> retval)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
|--
  “ ((coef_Znth (cur_num) (c1) (0)) = (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) ”
.

Definition generate_new_constr_partial_solve_wit_17_aux :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
  **  (store_Z retval_5 0 )
|--
  “ (retval_5 <> 0) ”
  &&  “ ((Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) <> 0) ”
  &&  “ ((coef_Znth (cur_num) (c1) (0)) = (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )) ”
  &&  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (store_Z retval_5 0 )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
.

Definition generate_new_constr_partial_solve_wit_17 := generate_new_constr_partial_solve_wit_17_pure -> generate_new_constr_partial_solve_wit_17_aux.

Definition generate_new_constr_partial_solve_wit_18 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (retval_6 <> 0)) (PreH2 : (retval_5 <> 0)) (PreH3 : (retval_4 <> 0)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X )) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < (num + 1 ))) (PreH10 : (num <= (INT_MAX - 1 ))) (PreH11 : (r1 <> 0)) (PreH12 : (r2 <> 0)),
  (store_Z retval_5 ((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
|--
  “ (retval_6 <> 0) ”
  &&  “ (retval_5 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1) (c2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (store_Z retval_5 ((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z retval_3 (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) )
  **  (store_Z retval_4 ((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) )
  **  (store_Z retval_2 (-(coef_Znth (cur_num) (c2) (0))) )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z retval_6 0 )
.

Definition generate_new_constr_partial_solve_wit_19 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (an: Z) (bn: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z)  (PreH1 : (i <= num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (store_Z an an_v )
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i <= num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  (store_Z tmp tmp_v )
  **  (store_Z m1 (bn_v ÷ g_v ) )
  **  (store_Z (r1 + (i * sizeof( "__mpz_struct" ))) (coef_Znth (i) (c1) (0)) )
  **  (mpz_coef_array_missing_i_rec r1 i 0 (num + 1 ) c1 )
  **  (store_Z an an_v )
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
  **  (store_Z m2 m2_v )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_20 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (i: Z) (res: Z) (an: Z) (bn: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z)  (PreH1 : (i <= num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z tmp ((bn_v ÷ g_v ) * (coef_Znth (i) (c1) (0)) ) )
  **  (store_Z m1 (bn_v ÷ g_v ) )
  **  (store_Z an an_v )
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
  **  (store_Z m2 m2_v )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i <= num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  (store_Z tmp (((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd (an_v) (bn_v)) ) * (coef_Znth (((@Zlength Z) (prefix))) (c1) (0)) ) )
  **  (store_Z m2 (an_v ÷ g_v ) )
  **  (store_Z (r2 + (i * sizeof( "__mpz_struct" ))) (coef_Znth (i) (c2) (0)) )
  **  (mpz_coef_array_missing_i_rec r2 i 0 (num + 1 ) c2 )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z m1 (bn_v ÷ g_v ) )
  **  (store_Z an an_v )
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_21 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (i: Z) (res: Z) (an: Z) (bn: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z)  (PreH1 : (i <= num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (store_Z tmp ((((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd (an_v) (bn_v)) ) * (coef_Znth (((@Zlength Z) (prefix))) (c1) (0)) ) + ((an_v ÷ g_v ) * (coef_Znth (i) (c2) (0)) ) ) )
  **  (store_Z m2 (an_v ÷ g_v ) )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z m1 (bn_v ÷ g_v ) )
  **  (store_Z an an_v )
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i <= num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  (store_Z (res + (i * sizeof( "__mpz_struct" ))) (coef_Znth (i) (c3) (0)) )
  **  (store_Z tmp ((((-(coef_Znth (cur_num) (c2) (0))) ÷ (Zgcd ((coef_Znth (cur_num) (c1) (0))) ((-(coef_Znth (cur_num) (c2) (0))))) ) * (coef_Znth (((@Zlength Z) (prefix))) (c1) (0)) ) + (((coef_Znth (cur_num) (c1) (0)) ÷ (Zgcd (an_v) (bn_v)) ) * (coef_Znth (((@Zlength Z) (prefix))) (c2) (0)) ) ) )
  **  (mpz_coef_array_missing_i_rec res i 0 (num + 1 ) c3 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (store_Z m2 (an_v ÷ g_v ) )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (store_Z m1 (bn_v ÷ g_v ) )
  **  (store_Z an an_v )
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
.

Definition generate_new_constr_partial_solve_wit_22 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (an: Z) (bn: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (store_Z an an_v )
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  (store_Z an (coef_Znth (cur_num) (c1) (0)) )
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_23 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (an: Z) (bn: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  ((&((an)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((an)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((an)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  ((&((an)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((an)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((an)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_24 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (bn: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (store_Z bn bn_v )
  **  (store_Z gcd_val g_v )
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  (store_Z bn (-(coef_Znth (cur_num) (c2) (0))) )
  **  (store_Z gcd_val g_v )
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_25 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (bn: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  ((&((bn)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((bn)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((bn)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z gcd_val g_v )
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  ((&((bn)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((bn)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((bn)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z gcd_val g_v )
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_26 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (store_Z gcd_val g_v )
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  (store_Z gcd_val (Zgcd (an_v) (bn_v)) )
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_27 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (gcd_val: Z) (m1: Z) (m2: Z) (tmp: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  ((&((gcd_val)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((gcd_val)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((gcd_val)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  ((&((gcd_val)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((gcd_val)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((gcd_val)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_28 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (m1: Z) (m2: Z) (tmp: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (store_Z m1 m1_v )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  (store_Z m1 (bn_v ÷ g_v ) )
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_29 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (m1: Z) (m2: Z) (tmp: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  ((&((m1)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((m1)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((m1)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  ((&((m1)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((m1)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((m1)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_30 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (m2: Z) (tmp: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (store_Z m2 m2_v )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  (store_Z m2 (an_v ÷ g_v ) )
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_31 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (m2: Z) (tmp: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  ((&((m2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((m2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((m2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  ((&((m2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((m2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((m2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_32 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (tmp_v: Z) (i: Z) (res: Z) (tmp: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  (store_Z tmp tmp_v )
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

Definition generate_new_constr_partial_solve_wit_33 :=
forall (c1: Constraint) (c2: Constraint) (X: (Constraint -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (c3: Constraint) (prefix: (@list Z)) (an_v: Z) (bn_v: Z) (g_v: Z) (m1_v: Z) (m2_v: Z) (i: Z) (res: Z) (tmp: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i > num)) (PreH2 : ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X )) (PreH3 : (an_v = (coef_Znth (cur_num) (c1) (0)))) (PreH4 : (bn_v = (-(coef_Znth (cur_num) (c2) (0))))) (PreH5 : (g_v = (Zgcd (an_v) (bn_v)))) (PreH6 : (m1_v = (bn_v ÷ g_v ))) (PreH7 : (m2_v = (an_v ÷ g_v ))) (PreH8 : (0 <= i)) (PreH9 : (i <= (num + 1 ))) (PreH10 : (i = ((@Zlength Z) (prefix)))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < (num + 1 ))) (PreH13 : (num <= (INT_MAX - 1 ))) (PreH14 : (r1 <> 0)) (PreH15 : (r2 <> 0)) (PreH16 : (res <> 0)) (PreH17 : ((coef_Zlength (c1)) = (num + 1 ))) (PreH18 : ((coef_Zlength (c2)) = (num + 1 ))) (PreH19 : ((coef_Zlength (c3)) = (num + 1 ))) (PreH20 : (coef_pre_eq i c3 (list_Constraint (prefix)) )),
  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
|--
  “ (i > num) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_from (m1_v) (m2_v) (c1) (c2) (i) (prefix)) X ) ”
  &&  “ (an_v = (coef_Znth (cur_num) (c1) (0))) ”
  &&  “ (bn_v = (-(coef_Znth (cur_num) (c2) (0)))) ”
  &&  “ (g_v = (Zgcd (an_v) (bn_v))) ”
  &&  “ (m1_v = (bn_v ÷ g_v )) ”
  &&  “ (m2_v = (an_v ÷ g_v )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (num + 1 )) ”
  &&  “ (i = ((@Zlength Z) (prefix))) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ (res <> 0) ”
  &&  “ ((coef_Zlength (c1)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c2)) = (num + 1 )) ”
  &&  “ ((coef_Zlength (c3)) = (num + 1 )) ”
  &&  “ (coef_pre_eq i c3 (list_Constraint (prefix)) ) ”
  &&  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array res (num + 1 ) c3 )
.

(*----- Function generate_new_constraint_list -----*)

Definition generate_new_constraint_list_safety_wit_1 :=
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (init: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (acc: (@list Constraint)) (p1: Z) (res: Z)  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) (generate_new_constraint_list_loop (cur_num) (l12) (l2) (acc)) X )) (PreH2 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH3 : (n = (num + 1 ))) (PreH4 : (1 <= cur_num)) (PreH5 : (cur_num < n)) (PreH6 : (num <= (INT_MAX - 1 ))),
  ((( &( "cur_num" ) )) # Int  |-> cur_num)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "init" ) )) # Ptr  |-> init)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  ((( &( "p1" ) )) # Ptr  |-> p1)
  **  (InequList_seg r1 p1 n l11 )
  **  (InequList p1 n l12 )
  **  (InequList r2 n l2 )
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (InequList res n acc )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition generate_new_constraint_list_safety_wit_2 :=
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (init: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (acc: (@list Constraint)) (p1: Z) (p2: Z) (res: Z)  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur) (l22) (acc))) ((generate_new_constraint_list_loop (cur_num) (l12_tail) (l2)))) X )) (PreH2 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH3 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH4 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH5 : (p1 <> 0)) (PreH6 : (n = (num + 1 ))) (PreH7 : (1 <= cur_num)) (PreH8 : (cur_num < n)) (PreH9 : (num <= (INT_MAX - 1 ))),
  ((( &( "cur_num" ) )) # Int  |-> cur_num)
  **  ((( &( "p1" ) )) # Ptr  |-> p1)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "init" ) )) # Ptr  |-> init)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (InequList_seg r1 p1 n l11 )
  **  (InequList p1 n l12 )
  **  ((( &( "p2" ) )) # Ptr  |-> p2)
  **  (InequList_seg r2 p2 n l21 )
  **  (InequList p2 n l22 )
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (InequList res n acc )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition generate_new_constraint_list_entail_wit_1 :=
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (l_init: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (init: Z)  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) (generate_new_constraint_list_prog (cur_num) (l1) (l2) (l_init)) X )) (PreH2 : (n = (num + 1 ))) (PreH3 : (1 <= cur_num)) (PreH4 : (cur_num < n)) (PreH5 : (num <= (INT_MAX - 1 ))),
  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList init n l_init )
|--
  EX (l11: (@list Constraint))  (l12: (@list Constraint))  (acc: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) (generate_new_constraint_list_loop (cur_num) (l12) (l2) (acc)) X ) ”
  &&  “ (l1 = ((@app Constraint) (l11) (l12))) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (InequList_seg r1 r1 n l11 )
  **  (InequList r1 n l12 )
  **  (InequList r2 n l2 )
  **  (InequList init n acc )
) \/
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (l_init: (@list Constraint)) (num: Z) (cur_num: Z)  (PreH1 : (n = (num + 1 ))) (PreH2 : (1 <= cur_num)) (PreH3 : (cur_num < n)) (PreH4 : (num <= (INT_MAX - 1 ))),
  TT && emp 
|--
  “ (l1 = ((@app Constraint) ((@nil Constraint)) (l1))) ”
  &&  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (generate_new_constraint_list_prog (cur_num) (l1) (l2) (l_init)) (generate_new_constraint_list_loop (cur_num) (l1) (l2) (l_init)) ) ”
  &&  emp
).

Definition generate_new_constraint_list_entail_wit_1_split_goal_1 :=
forall (n: Z) (l1: (@list Constraint)) (num: Z) (cur_num: Z)  (PreH1 : (n = (num + 1 ))) (PreH2 : (1 <= cur_num)) (PreH3 : (cur_num < n)) (PreH4 : (num <= (INT_MAX - 1 ))),
  (l1 = ((@app Constraint) ((@nil Constraint)) (l1)))
.

Definition generate_new_constraint_list_entail_wit_1_split_goal_2 :=
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (l_init: (@list Constraint)) (num: Z) (cur_num: Z)  (PreH1 : (n = (num + 1 ))) (PreH2 : (1 <= cur_num)) (PreH3 : (cur_num < n)) (PreH4 : (num <= (INT_MAX - 1 ))),
  ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (generate_new_constraint_list_prog (cur_num) (l1) (l2) (l_init)) (generate_new_constraint_list_loop (cur_num) (l1) (l2) (l_init)) )
.

Definition generate_new_constraint_list_entail_wit_2 :=
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (acc: (@list Constraint)) (p1: Z) (res: Z)  (PreH1 : (p1 <> 0)) (PreH2 : ((@safeExec unit (@list Constraint)) (@ATrue unit) (generate_new_constraint_list_loop (cur_num) (l12) (l2) (acc)) X )) (PreH3 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH4 : (n = (num + 1 ))) (PreH5 : (1 <= cur_num)) (PreH6 : (cur_num < n)) (PreH7 : (num <= (INT_MAX - 1 ))),
  (InequList_seg r1 p1 n l11 )
  **  (InequList p1 n l12 )
  **  (InequList r2 n l2 )
  **  (InequList res n acc )
|--
  EX (l11_2: (@list Constraint))  (l12_2: (@list Constraint))  (l12_tail: (@list Constraint))  (c1_cur: Constraint)  (l21: (@list Constraint))  (l22: (@list Constraint))  (acc_2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur) (l22) (acc_2))) ((generate_new_constraint_list_loop (cur_num) (l12_tail) (l2)))) X ) ”
  &&  “ (l1 = ((@app Constraint) (l11_2) (l12_2))) ”
  &&  “ (l12_2 = ((@cons Constraint) (c1_cur) (l12_tail))) ”
  &&  “ (l2 = ((@app Constraint) (l21) (l22))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (InequList_seg r1 p1 n l11_2 )
  **  (InequList p1 n l12_2 )
  **  (InequList_seg r2 r2 n l21 )
  **  (InequList r2 n l22 )
  **  (InequList res n acc_2 )
) \/
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (acc: (@list Constraint)) (p1: Z)  (PreH1 : (p1 <> 0)) (PreH2 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH3 : (n = (num + 1 ))) (PreH4 : (1 <= cur_num)) (PreH5 : (cur_num < n)) (PreH6 : (num <= (INT_MAX - 1 ))),
  TT && emp 
|--
  EX (l12_tail: (@list Constraint))  (c1_cur: Constraint) ,
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (generate_new_constraint_list_loop (cur_num) (l12) (l2) (acc)) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur) (l2) (acc))) ((generate_new_constraint_list_loop (cur_num) (l12_tail) (l2)))) ) ”
  &&  “ (l12 = ((@cons Constraint) (c1_cur) (l12_tail))) ”
  &&  “ (((@app Constraint) (l11) (l12)) = ((@app Constraint) (l11) (((@cons Constraint) (c1_cur) (l12_tail))))) ”
  &&  “ (l2 = ((@app Constraint) ((@nil Constraint)) (l2))) ”
  &&  emp
).

Definition generate_new_constraint_list_entail_wit_3 :=
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (acc: (@list Constraint)) (p1: Z) (p2: Z) (res: Z)  (PreH1 : (p2 <> 0)) (PreH2 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur) (l22) (acc))) ((generate_new_constraint_list_loop (cur_num) (l12_tail) (l2)))) X )) (PreH3 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH4 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH5 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH6 : (p1 <> 0)) (PreH7 : (n = (num + 1 ))) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < n)) (PreH10 : (num <= (INT_MAX - 1 ))),
  (InequList_seg r1 p1 n l11 )
  **  (InequList p1 n l12 )
  **  (InequList_seg r2 p2 n l21 )
  **  (InequList p2 n l22 )
  **  (InequList res n acc )
|--
  EX (l11_2: (@list Constraint))  (l12_2: (@list Constraint))  (l12_tail_2: (@list Constraint))  (c1_cur_2: Constraint)  (l21_2: (@list Constraint))  (l22_2: (@list Constraint))  (l22_tail: (@list Constraint))  (c2_cur: Constraint)  (acc_2: (@list Constraint))  (p1_coef: Z)  (p2_coef: Z)  (p1_next: Z)  (p2_next: Z) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Constraint (@list Constraint)) ((generate_new_constr_prog (cur_num) (c1_cur_2) (c2_cur))) ((generate_new_constraints_after_one (cur_num) (c1_cur_2) (l22_tail) (acc_2) (l12_tail_2) (l2)))) X ) ”
  &&  “ (l1 = ((@app Constraint) (l11_2) (l12_2))) ”
  &&  “ (l12_2 = ((@cons Constraint) (c1_cur_2) (l12_tail_2))) ”
  &&  “ (l2 = ((@app Constraint) (l21_2) (l22_2))) ”
  &&  “ (l22_2 = ((@cons Constraint) (c2_cur) (l22_tail))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p1_coef <> 0) ”
  &&  “ (p2_coef <> 0) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> p1_coef)
  **  ((&((p2)  # "InequList" ->ₛ "coef")) # Ptr  |-> p2_coef)
  **  (InequList_seg r1 p1 n l11_2 )
  **  (mpz_coef_array p1_coef n c1_cur_2 )
  **  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> p1_next)
  **  (InequList p1_next n l12_tail_2 )
  **  (InequList_seg r2 p2 n l21_2 )
  **  (mpz_coef_array p2_coef n c2_cur )
  **  ((&((p2)  # "InequList" ->ₛ "next")) # Ptr  |-> p2_next)
  **  (InequList p2_next n l22_tail )
  **  (InequList res n acc_2 )
) \/
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (acc: (@list Constraint)) (p1: Z) (p2: Z) (x: Constraint) (l0: (@list Constraint)) (h: Z) (x_2: Constraint) (l0_2: (@list Constraint)) (h_2: Z)  (PreH1 : (h_2 <> 0)) (PreH2 : (l22 = ((@cons Constraint) (x_2) (l0_2)))) (PreH3 : (h <> 0)) (PreH4 : (l12 = ((@cons Constraint) (x) (l0)))) (PreH5 : (p2 <> 0)) (PreH6 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH7 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH8 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH9 : (p1 <> 0)) (PreH10 : (n = (num + 1 ))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < n)) (PreH13 : (num <= (INT_MAX - 1 ))),
  TT && emp 
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur) (l22) (acc))) ((generate_new_constraint_list_loop (cur_num) (l12_tail) (l2)))) ((@Monad.bind ( MonadErr.M  unit) _ Constraint (@list Constraint)) ((generate_new_constr_prog (cur_num) (x) (x_2))) ((generate_new_constraints_after_one (cur_num) (x) (l0_2) (acc) (l0) (l2)))) ) ”
  &&  emp
).

Definition generate_new_constraint_list_entail_wit_3_split_goal_1 :=
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (acc: (@list Constraint)) (p1: Z) (p2: Z) (x: Constraint) (l0: (@list Constraint)) (h: Z) (x_2: Constraint) (l0_2: (@list Constraint)) (h_2: Z)  (PreH1 : (h_2 <> 0)) (PreH2 : (l22 = ((@cons Constraint) (x_2) (l0_2)))) (PreH3 : (h <> 0)) (PreH4 : (l12 = ((@cons Constraint) (x) (l0)))) (PreH5 : (p2 <> 0)) (PreH6 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH7 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH8 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH9 : (p1 <> 0)) (PreH10 : (n = (num + 1 ))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < n)) (PreH13 : (num <= (INT_MAX - 1 ))),
  ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur) (l22) (acc))) ((generate_new_constraint_list_loop (cur_num) (l12_tail) (l2)))) ((@Monad.bind ( MonadErr.M  unit) _ Constraint (@list Constraint)) ((generate_new_constr_prog (cur_num) (x) (x_2))) ((generate_new_constraints_after_one (cur_num) (x) (l0_2) (acc) (l0) (l2)))) )
.

Definition generate_new_constraint_list_entail_wit_4 :=
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (l22_tail: (@list Constraint)) (c2_cur: Constraint) (acc: (@list Constraint)) (p1: Z) (p2: Z) (p1_coef: Z) (p2_coef: Z) (p1_next: Z) (p2_next: Z) (retval: Z) (c3: Constraint) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf Constraint (@ MonadErr.M  unit (@list Constraint))) ((generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2))) (c3)) X )) (PreH4 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH5 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH6 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH7 : (l22 = ((@cons Constraint) (c2_cur) (l22_tail)))) (PreH8 : (p1 <> 0)) (PreH9 : (p2 <> 0)) (PreH10 : (p1_coef <> 0)) (PreH11 : (p2_coef <> 0)) (PreH12 : (n = (num + 1 ))) (PreH13 : (1 <= cur_num)) (PreH14 : (cur_num < n)) (PreH15 : (num <= (INT_MAX - 1 ))),
  (InequList retval_2 (num + 1 ) ((@cons Constraint) (c3) (acc)) )
  **  (mpz_coef_array p1_coef (num + 1 ) c1_cur )
  **  (mpz_coef_array p2_coef (num + 1 ) c2_cur )
  **  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> p1_coef)
  **  ((&((p2)  # "InequList" ->ₛ "coef")) # Ptr  |-> p2_coef)
  **  (InequList_seg r1 p1 n l11 )
  **  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> p1_next)
  **  (InequList p1_next n l12_tail )
  **  (InequList_seg r2 p2 n l21 )
  **  ((&((p2)  # "InequList" ->ₛ "next")) # Ptr  |-> p2_next)
  **  (InequList p2_next n l22_tail )
|--
  EX (l11_2: (@list Constraint))  (l12_2: (@list Constraint))  (l12_tail_2: (@list Constraint))  (c1_cur_2: Constraint)  (l21_2: (@list Constraint))  (l22_2: (@list Constraint))  (acc_2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur_2) (l22_2) (acc_2))) ((generate_new_constraint_list_loop (cur_num) (l12_tail_2) (l2)))) X ) ”
  &&  “ (l1 = ((@app Constraint) (l11_2) (l12_2))) ”
  &&  “ (l12_2 = ((@cons Constraint) (c1_cur_2) (l12_tail_2))) ”
  &&  “ (l2 = ((@app Constraint) (l21_2) (l22_2))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (InequList_seg r1 p1 n l11_2 )
  **  (InequList p1 n l12_2 )
  **  (InequList_seg r2 p2_next n l21_2 )
  **  (InequList p2_next n l22_2 )
  **  (InequList retval_2 n acc_2 )
) \/
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (r2: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (l22_tail: (@list Constraint)) (c2_cur: Constraint) (acc: (@list Constraint)) (p1: Z) (p2: Z) (p1_coef: Z) (p2_coef: Z) (p2_next: Z) (retval: Z) (c3: Constraint) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH4 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH5 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH6 : (l22 = ((@cons Constraint) (c2_cur) (l22_tail)))) (PreH7 : (p1 <> 0)) (PreH8 : (p2 <> 0)) (PreH9 : (p1_coef <> 0)) (PreH10 : (p2_coef <> 0)) (PreH11 : (n = (num + 1 ))) (PreH12 : (1 <= cur_num)) (PreH13 : (cur_num < n)) (PreH14 : (num <= (INT_MAX - 1 ))),
  (mpz_coef_array p2_coef (num + 1 ) c2_cur )
  **  ((&((p2)  # "InequList" ->ₛ "coef")) # Ptr  |-> p2_coef)
  **  (InequList_seg r2 p2 n l21 )
  **  ((&((p2)  # "InequList" ->ₛ "next")) # Ptr  |-> p2_next)
|--
  EX (l21_2: (@list Constraint)) ,
  “ ((num + 1 ) = n) ”
  &&  “ (p1_coef <> 0) ”
  &&  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf Constraint (@ MonadErr.M  unit (@list Constraint))) ((generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2))) (c3)) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur) (l22_tail) (((@cons Constraint) (c3) (acc))))) ((generate_new_constraint_list_loop (cur_num) (l12_tail) (l2)))) ) ”
  &&  “ ((num + 1 ) = n) ”
  &&  “ (l1 = ((@app Constraint) (l11) (((@cons Constraint) (c1_cur) (l12_tail))))) ”
  &&  “ (l2 = ((@app Constraint) (l21_2) (l22_tail))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (InequList_seg r2 p2_next n l21_2 )
).

Definition generate_new_constraint_list_entail_wit_5 :=
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (acc: (@list Constraint)) (p1: Z) (p2: Z) (res: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (h <> 0)) (PreH2 : (l12 = ((@cons Constraint) (x) (l0)))) (PreH3 : (p2 = 0)) (PreH4 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur) (l22) (acc))) ((generate_new_constraint_list_loop (cur_num) (l12_tail) (l2)))) X )) (PreH5 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH6 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH7 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH8 : (p1 <> 0)) (PreH9 : (n = (num + 1 ))) (PreH10 : (1 <= cur_num)) (PreH11 : (cur_num < n)) (PreH12 : (num <= (INT_MAX - 1 ))),
  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  (mpz_coef_array h n x )
  **  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList_seg r1 p1 n l11 )
  **  (InequList_seg r2 p2 n l21 )
  **  (InequList p2 n l22 )
  **  (InequList res n acc )
|--
  EX (l11_2: (@list Constraint))  (l12_2: (@list Constraint))  (acc_2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) (generate_new_constraint_list_loop (cur_num) (l12_2) (l2) (acc_2)) X ) ”
  &&  “ (l1 = ((@app Constraint) (l11_2) (l12_2))) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (InequList_seg r1 y n l11_2 )
  **  (InequList y n l12_2 )
  **  (InequList r2 n l2 )
  **  (InequList res n acc_2 )
) \/
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (acc: (@list Constraint)) (p1: Z) (p2: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (h <> 0)) (PreH2 : (l12 = ((@cons Constraint) (x) (l0)))) (PreH3 : (p2 = 0)) (PreH4 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH5 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH6 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH7 : (p1 <> 0)) (PreH8 : (n = (num + 1 ))) (PreH9 : (1 <= cur_num)) (PreH10 : (cur_num < n)) (PreH11 : (num <= (INT_MAX - 1 ))),
  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (mpz_coef_array h n x )
  **  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList_seg r1 p1 n l11 )
  **  (InequList_seg r2 p2 n l21 )
  **  (InequList p2 n l22 )
|--
  EX (l11_2: (@list Constraint)) ,
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur) (l22) (acc))) ((generate_new_constraint_list_loop (cur_num) (l12_tail) (l2)))) (generate_new_constraint_list_loop (cur_num) (l0) (l2) (acc)) ) ”
  &&  “ (l1 = ((@app Constraint) (l11_2) (l0))) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (InequList_seg r1 y n l11_2 )
  **  (InequList r2 n l2 )
).

Definition generate_new_constraint_list_return_wit_1 :=
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (acc: (@list Constraint)) (p1: Z) (res: Z)  (PreH1 : (p1 = 0)) (PreH2 : ((@safeExec unit (@list Constraint)) (@ATrue unit) (generate_new_constraint_list_loop (cur_num) (l12) (l2) (acc)) X )) (PreH3 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH4 : (n = (num + 1 ))) (PreH5 : (1 <= cur_num)) (PreH6 : (cur_num < n)) (PreH7 : (num <= (INT_MAX - 1 ))),
  (InequList_seg r1 p1 n l11 )
  **  (InequList p1 n l12 )
  **  (InequList r2 n l2 )
  **  (InequList res n acc )
|--
  EX (l3: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l3)) X ) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList res n l3 )
) \/
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (r1: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (acc: (@list Constraint)) (p1: Z)  (PreH1 : (p1 = 0)) (PreH2 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH3 : (n = (num + 1 ))) (PreH4 : (1 <= cur_num)) (PreH5 : (cur_num < n)) (PreH6 : (num <= (INT_MAX - 1 ))),
  (InequList_seg r1 p1 n l11 )
  **  (InequList p1 n l12 )
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (generate_new_constraint_list_loop (cur_num) (l12) (l2) (acc)) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (acc)) ) ”
  &&  (InequList r1 n l1 )
).

Definition generate_new_constraint_list_return_wit_1_split_goal_1 :=
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (r1: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (acc: (@list Constraint)) (p1: Z)  (PreH1 : (p1 = 0)) (PreH2 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH3 : (n = (num + 1 ))) (PreH4 : (1 <= cur_num)) (PreH5 : (cur_num < n)) (PreH6 : (num <= (INT_MAX - 1 ))),
  (InequList_seg r1 p1 n l11 )
  **  (InequList p1 n l12 )
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (generate_new_constraint_list_loop (cur_num) (l12) (l2) (acc)) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (acc)) ) ”
.

Definition generate_new_constraint_list_return_wit_1_split_goal_spatial :=
forall (n: Z) (l1: (@list Constraint)) (r1: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (p1: Z)  (PreH1 : (p1 = 0)) (PreH2 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH3 : (n = (num + 1 ))) (PreH4 : (1 <= cur_num)) (PreH5 : (cur_num < n)) (PreH6 : (num <= (INT_MAX - 1 ))),
  (InequList_seg r1 p1 n l11 )
  **  (InequList p1 n l12 )
|--
  (InequList r1 n l1 )
.

Definition generate_new_constraint_list_partial_solve_wit_1_pure :=
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (init: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (l22_tail: (@list Constraint)) (c2_cur: Constraint) (acc: (@list Constraint)) (p1: Z) (p2: Z) (p1_coef: Z) (p2_coef: Z) (p1_next: Z) (p2_next: Z) (res: Z)  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Constraint (@list Constraint)) ((generate_new_constr_prog (cur_num) (c1_cur) (c2_cur))) ((generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2)))) X )) (PreH2 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH3 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH4 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH5 : (l22 = ((@cons Constraint) (c2_cur) (l22_tail)))) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p1_coef <> 0)) (PreH9 : (p2_coef <> 0)) (PreH10 : (n = (num + 1 ))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < n)) (PreH13 : (num <= (INT_MAX - 1 ))),
  ((( &( "tmp" ) )) # Ptr  |->_)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
  **  ((( &( "p1" ) )) # Ptr  |-> p1)
  **  ((( &( "p2" ) )) # Ptr  |-> p2)
  **  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> p1_coef)
  **  ((&((p2)  # "InequList" ->ₛ "coef")) # Ptr  |-> p2_coef)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "init" ) )) # Ptr  |-> init)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (InequList_seg r1 p1 n l11 )
  **  (mpz_coef_array p1_coef n c1_cur )
  **  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> p1_next)
  **  (InequList p1_next n l12_tail )
  **  (InequList_seg r2 p2 n l21 )
  **  (mpz_coef_array p2_coef n c2_cur )
  **  ((&((p2)  # "InequList" ->ₛ "next")) # Ptr  |-> p2_next)
  **  (InequList p2_next n l22_tail )
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (InequList res n acc )
|--
  “ ((@equiv (Constraint -> (@ MonadErr.M  unit (@list Constraint))) _) (generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2)) (generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2)) ) ”
) \/
(
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (init: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (l22_tail: (@list Constraint)) (c2_cur: Constraint) (acc: (@list Constraint)) (p1: Z) (p2: Z) (p1_coef: Z) (p2_coef: Z) (p1_next: Z) (p2_next: Z) (res: Z)  (PreH1 : (num <= INT_MAX)) (PreH2 : (cur_num <= INT_MAX)) (PreH3 : (num >= INT_MIN)) (PreH4 : (cur_num >= INT_MIN)) (PreH5 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Constraint (@list Constraint)) ((generate_new_constr_prog (cur_num) (c1_cur) (c2_cur))) ((generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2)))) X )) (PreH6 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH7 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH8 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH9 : (l22 = ((@cons Constraint) (c2_cur) (l22_tail)))) (PreH10 : (p1 <> 0)) (PreH11 : (p2 <> 0)) (PreH12 : (p1_coef <> 0)) (PreH13 : (p2_coef <> 0)) (PreH14 : (n = (num + 1 ))) (PreH15 : (1 <= cur_num)) (PreH16 : (cur_num < n)) (PreH17 : (num <= (INT_MAX - 1 ))),
  ((( &( "tmp" ) )) # Ptr  |->_)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
  **  ((( &( "p1" ) )) # Ptr  |-> p1)
  **  ((( &( "p2" ) )) # Ptr  |-> p2)
  **  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> p1_coef)
  **  ((&((p2)  # "InequList" ->ₛ "coef")) # Ptr  |-> p2_coef)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "init" ) )) # Ptr  |-> init)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (InequList_seg r1 p1 n l11 )
  **  (mpz_coef_array p1_coef n c1_cur )
  **  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> p1_next)
  **  (InequList p1_next n l12_tail )
  **  (InequList_seg r2 p2 n l21 )
  **  (mpz_coef_array p2_coef n c2_cur )
  **  ((&((p2)  # "InequList" ->ₛ "next")) # Ptr  |-> p2_next)
  **  (InequList p2_next n l22_tail )
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (InequList res n acc )
|--
  “ ((@equiv (Constraint -> (@ MonadErr.M  unit (@list Constraint))) _) (generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2)) (generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2)) ) ”
).

Definition generate_new_constraint_list_partial_solve_wit_1_pure_split_goal_1 :=
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (init: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (l22_tail: (@list Constraint)) (c2_cur: Constraint) (acc: (@list Constraint)) (p1: Z) (p2: Z) (p1_coef: Z) (p2_coef: Z) (p1_next: Z) (p2_next: Z) (res: Z)  (PreH1 : (num <= INT_MAX)) (PreH2 : (cur_num <= INT_MAX)) (PreH3 : (num >= INT_MIN)) (PreH4 : (cur_num >= INT_MIN)) (PreH5 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Constraint (@list Constraint)) ((generate_new_constr_prog (cur_num) (c1_cur) (c2_cur))) ((generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2)))) X )) (PreH6 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH7 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH8 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH9 : (l22 = ((@cons Constraint) (c2_cur) (l22_tail)))) (PreH10 : (p1 <> 0)) (PreH11 : (p2 <> 0)) (PreH12 : (p1_coef <> 0)) (PreH13 : (p2_coef <> 0)) (PreH14 : (n = (num + 1 ))) (PreH15 : (1 <= cur_num)) (PreH16 : (cur_num < n)) (PreH17 : (num <= (INT_MAX - 1 ))),
  ((( &( "tmp" ) )) # Ptr  |->_)
  **  ((( &( "cur_num" ) )) # Int  |-> cur_num)
  **  ((( &( "p1" ) )) # Ptr  |-> p1)
  **  ((( &( "p2" ) )) # Ptr  |-> p2)
  **  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> p1_coef)
  **  ((&((p2)  # "InequList" ->ₛ "coef")) # Ptr  |-> p2_coef)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r2" ) )) # Ptr  |-> r2)
  **  ((( &( "init" ) )) # Ptr  |-> init)
  **  ((( &( "num" ) )) # Int  |-> num)
  **  (InequList_seg r1 p1 n l11 )
  **  (mpz_coef_array p1_coef n c1_cur )
  **  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> p1_next)
  **  (InequList p1_next n l12_tail )
  **  (InequList_seg r2 p2 n l21 )
  **  (mpz_coef_array p2_coef n c2_cur )
  **  ((&((p2)  # "InequList" ->ₛ "next")) # Ptr  |-> p2_next)
  **  (InequList p2_next n l22_tail )
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (InequList res n acc )
|--
  “ ((@equiv (Constraint -> (@ MonadErr.M  unit (@list Constraint))) _) (generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2)) (generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2)) ) ”
.

Definition generate_new_constraint_list_partial_solve_wit_1_aux :=
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (l22_tail: (@list Constraint)) (c2_cur: Constraint) (acc: (@list Constraint)) (p1: Z) (p2: Z) (p1_coef: Z) (p2_coef: Z) (p1_next: Z) (p2_next: Z) (res: Z)  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Constraint (@list Constraint)) ((generate_new_constr_prog (cur_num) (c1_cur) (c2_cur))) ((generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2)))) X )) (PreH2 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH3 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH4 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH5 : (l22 = ((@cons Constraint) (c2_cur) (l22_tail)))) (PreH6 : (p1 <> 0)) (PreH7 : (p2 <> 0)) (PreH8 : (p1_coef <> 0)) (PreH9 : (p2_coef <> 0)) (PreH10 : (n = (num + 1 ))) (PreH11 : (1 <= cur_num)) (PreH12 : (cur_num < n)) (PreH13 : (num <= (INT_MAX - 1 ))),
  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> p1_coef)
  **  ((&((p2)  # "InequList" ->ₛ "coef")) # Ptr  |-> p2_coef)
  **  (InequList_seg r1 p1 n l11 )
  **  (mpz_coef_array p1_coef n c1_cur )
  **  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> p1_next)
  **  (InequList p1_next n l12_tail )
  **  (InequList_seg r2 p2 n l21 )
  **  (mpz_coef_array p2_coef n c2_cur )
  **  ((&((p2)  # "InequList" ->ₛ "next")) # Ptr  |-> p2_next)
  **  (InequList p2_next n l22_tail )
  **  (InequList res n acc )
|--
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Constraint (@list Constraint)) ((generate_new_constr_prog (cur_num) (c1_cur) (c2_cur))) ((generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2)))) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (p1_coef <> 0) ”
  &&  “ (p2_coef <> 0) ”
  &&  “ (l1 = ((@app Constraint) (l11) (l12))) ”
  &&  “ (l12 = ((@cons Constraint) (c1_cur) (l12_tail))) ”
  &&  “ (l2 = ((@app Constraint) (l21) (l22))) ”
  &&  “ (l22 = ((@cons Constraint) (c2_cur) (l22_tail))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p1_coef <> 0) ”
  &&  “ (p2_coef <> 0) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (mpz_coef_array p1_coef (num + 1 ) c1_cur )
  **  (mpz_coef_array p2_coef (num + 1 ) c2_cur )
  **  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> p1_coef)
  **  ((&((p2)  # "InequList" ->ₛ "coef")) # Ptr  |-> p2_coef)
  **  (InequList_seg r1 p1 n l11 )
  **  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> p1_next)
  **  (InequList p1_next n l12_tail )
  **  (InequList_seg r2 p2 n l21 )
  **  ((&((p2)  # "InequList" ->ₛ "next")) # Ptr  |-> p2_next)
  **  (InequList p2_next n l22_tail )
  **  (InequList res n acc )
.

Definition generate_new_constraint_list_partial_solve_wit_1 := generate_new_constraint_list_partial_solve_wit_1_pure -> generate_new_constraint_list_partial_solve_wit_1_aux.

Definition generate_new_constraint_list_partial_solve_wit_2 :=
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (l22_tail: (@list Constraint)) (c2_cur: Constraint) (acc: (@list Constraint)) (p1: Z) (p2: Z) (p1_coef: Z) (p2_coef: Z) (p1_next: Z) (p2_next: Z) (res: Z) (retval: Z) (c3: Constraint)  (PreH1 : (retval <> 0)) (PreH2 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf Constraint (@ MonadErr.M  unit (@list Constraint))) ((generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2))) (c3)) X )) (PreH3 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH4 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH5 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH6 : (l22 = ((@cons Constraint) (c2_cur) (l22_tail)))) (PreH7 : (p1 <> 0)) (PreH8 : (p2 <> 0)) (PreH9 : (p1_coef <> 0)) (PreH10 : (p2_coef <> 0)) (PreH11 : (n = (num + 1 ))) (PreH12 : (1 <= cur_num)) (PreH13 : (cur_num < n)) (PreH14 : (num <= (INT_MAX - 1 ))),
  (mpz_coef_array p1_coef (num + 1 ) c1_cur )
  **  (mpz_coef_array p2_coef (num + 1 ) c2_cur )
  **  (mpz_coef_array retval (num + 1 ) c3 )
  **  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> p1_coef)
  **  ((&((p2)  # "InequList" ->ₛ "coef")) # Ptr  |-> p2_coef)
  **  (InequList_seg r1 p1 n l11 )
  **  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> p1_next)
  **  (InequList p1_next n l12_tail )
  **  (InequList_seg r2 p2 n l21 )
  **  ((&((p2)  # "InequList" ->ₛ "next")) # Ptr  |-> p2_next)
  **  (InequList p2_next n l22_tail )
  **  (InequList res n acc )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf Constraint (@ MonadErr.M  unit (@list Constraint))) ((generate_new_constraints_after_one (cur_num) (c1_cur) (l22_tail) (acc) (l12_tail) (l2))) (c3)) X ) ”
  &&  “ (l1 = ((@app Constraint) (l11) (l12))) ”
  &&  “ (l12 = ((@cons Constraint) (c1_cur) (l12_tail))) ”
  &&  “ (l2 = ((@app Constraint) (l21) (l22))) ”
  &&  “ (l22 = ((@cons Constraint) (c2_cur) (l22_tail))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p1_coef <> 0) ”
  &&  “ (p2_coef <> 0) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (mpz_coef_array retval (num + 1 ) c3 )
  **  (InequList res (num + 1 ) acc )
  **  (mpz_coef_array p1_coef (num + 1 ) c1_cur )
  **  (mpz_coef_array p2_coef (num + 1 ) c2_cur )
  **  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> p1_coef)
  **  ((&((p2)  # "InequList" ->ₛ "coef")) # Ptr  |-> p2_coef)
  **  (InequList_seg r1 p1 n l11 )
  **  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> p1_next)
  **  (InequList p1_next n l12_tail )
  **  (InequList_seg r2 p2 n l21 )
  **  ((&((p2)  # "InequList" ->ₛ "next")) # Ptr  |-> p2_next)
  **  (InequList p2_next n l22_tail )
.

Definition generate_new_constraint_list_partial_solve_wit_3 :=
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (l11: (@list Constraint)) (l12: (@list Constraint)) (l12_tail: (@list Constraint)) (c1_cur: Constraint) (l21: (@list Constraint)) (l22: (@list Constraint)) (acc: (@list Constraint)) (p1: Z) (p2: Z) (res: Z)  (PreH1 : (p2 = 0)) (PreH2 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur) (l22) (acc))) ((generate_new_constraint_list_loop (cur_num) (l12_tail) (l2)))) X )) (PreH3 : (l1 = ((@app Constraint) (l11) (l12)))) (PreH4 : (l12 = ((@cons Constraint) (c1_cur) (l12_tail)))) (PreH5 : (l2 = ((@app Constraint) (l21) (l22)))) (PreH6 : (p1 <> 0)) (PreH7 : (n = (num + 1 ))) (PreH8 : (1 <= cur_num)) (PreH9 : (cur_num < n)) (PreH10 : (num <= (INT_MAX - 1 ))),
  (InequList_seg r1 p1 n l11 )
  **  (InequList p1 n l12 )
  **  (InequList_seg r2 p2 n l21 )
  **  (InequList p2 n l22 )
  **  (InequList res n acc )
|--
  EX (x: Constraint)  (l0: (@list Constraint))  (y: Z)  (h: Z) ,
  “ (h <> 0) ”
  &&  “ (l12 = ((@cons Constraint) (x) (l0))) ”
  &&  “ (p2 = 0) ”
  &&  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraints_inner_loop (cur_num) (c1_cur) (l22) (acc))) ((generate_new_constraint_list_loop (cur_num) (l12_tail) (l2)))) X ) ”
  &&  “ (l1 = ((@app Constraint) (l11) (l12))) ”
  &&  “ (l12 = ((@cons Constraint) (c1_cur) (l12_tail))) ”
  &&  “ (l2 = ((@app Constraint) (l21) (l22))) ”
  &&  “ (p1 <> 0) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  ((&((p1)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList y n l0 )
  **  (mpz_coef_array h n x )
  **  ((&((p1)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList_seg r1 p1 n l11 )
  **  (InequList_seg r2 p2 n l21 )
  **  (InequList p2 n l22 )
  **  (InequList res n acc )
.

(*----- Function real_shadow -----*)

Definition real_shadow_safety_wit_1 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z)  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_loop_prog (cnt) (l)) X )) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= n)) (PreH4 : (n >= 1)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n <= (INT_MAX - 1 ))) (PreH7 : (BP0 <> 0)) (PreH8 : (pr <> 0)),
  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  (InequList r (n + 1 ) l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition real_shadow_safety_wit_2 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH2 : (eliminate_xn cnt l b )) (PreH3 : (form_BP up lo re b )) (PreH4 : (cnt >= 1)) (PreH5 : (0 <= cnt)) (PreH6 : (cnt <= n)) (PreH7 : (n >= 1)) (PreH8 : (n <= INT_MAX)) (PreH9 : (n <= (INT_MAX - 1 ))) (PreH10 : (BP0 <> 0)) (PreH11 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition real_shadow_safety_wit_3 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_remain = 0)) (PreH2 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH3 : (eliminate_xn cnt l b )) (PreH4 : (form_BP up lo re b )) (PreH5 : (cnt >= 1)) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= n)) (PreH8 : (n >= 1)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n <= (INT_MAX - 1 ))) (PreH11 : (BP0 <> 0)) (PreH12 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition real_shadow_safety_wit_4 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_upper = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH4 : (eliminate_xn cnt l b )) (PreH5 : (form_BP up lo re b )) (PreH6 : (cnt >= 1)) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= n)) (PreH9 : (n >= 1)) (PreH10 : (n <= INT_MAX)) (PreH11 : (n <= (INT_MAX - 1 ))) (PreH12 : (BP0 <> 0)) (PreH13 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition real_shadow_safety_wit_5 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_upper <> 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH4 : (eliminate_xn cnt l b )) (PreH5 : (form_BP up lo re b )) (PreH6 : (cnt >= 1)) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= n)) (PreH9 : (n >= 1)) (PreH10 : (n <= INT_MAX)) (PreH11 : (n <= (INT_MAX - 1 ))) (PreH12 : (BP0 <> 0)) (PreH13 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition real_shadow_safety_wit_6 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_remain <> 0)) (PreH2 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH3 : (eliminate_xn cnt l b )) (PreH4 : (form_BP up lo re b )) (PreH5 : (cnt >= 1)) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= n)) (PreH8 : (n >= 1)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n <= (INT_MAX - 1 ))) (PreH11 : (BP0 <> 0)) (PreH12 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition real_shadow_safety_wit_7 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_remain <> 0)) (PreH2 : (BP0_upper <> 0)) (PreH3 : (BP0_remain = 0)) (PreH4 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH5 : (eliminate_xn cnt l b )) (PreH6 : (form_BP up lo re b )) (PreH7 : (cnt >= 1)) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= n)) (PreH10 : (n >= 1)) (PreH11 : (n <= INT_MAX)) (PreH12 : (n <= (INT_MAX - 1 ))) (PreH13 : (BP0 <> 0)) (PreH14 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ False ”
.

Definition real_shadow_safety_wit_8 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_remain = 0)) (PreH2 : (BP0_remain <> 0)) (PreH3 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH4 : (eliminate_xn cnt l b )) (PreH5 : (form_BP up lo re b )) (PreH6 : (cnt >= 1)) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= n)) (PreH9 : (n >= 1)) (PreH10 : (n <= INT_MAX)) (PreH11 : (n <= (INT_MAX - 1 ))) (PreH12 : (BP0 <> 0)) (PreH13 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ False ”
.

Definition real_shadow_safety_wit_9 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_remain = 0)) (PreH2 : (BP0_upper <> 0)) (PreH3 : (BP0_remain = 0)) (PreH4 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH5 : (eliminate_xn cnt l b )) (PreH6 : (form_BP up lo re b )) (PreH7 : (cnt >= 1)) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= n)) (PreH10 : (n >= 1)) (PreH11 : (n <= INT_MAX)) (PreH12 : (n <= (INT_MAX - 1 ))) (PreH13 : (BP0 <> 0)) (PreH14 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition real_shadow_safety_wit_10 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_lower = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : (BP0_upper <> 0)) (PreH4 : (BP0_remain = 0)) (PreH5 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH6 : (eliminate_xn cnt l b )) (PreH7 : (form_BP up lo re b )) (PreH8 : (cnt >= 1)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= n)) (PreH11 : (n >= 1)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n <= (INT_MAX - 1 ))) (PreH14 : (BP0 <> 0)) (PreH15 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition real_shadow_safety_wit_11 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (retval: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X )) (PreH2 : (generate_new_constraints cnt up lo l4 )) (PreH3 : (l3 = ((@app Constraint) (l4) (re)))) (PreH4 : (BP0_remain <> 0)) (PreH5 : (BP0_remain <> 0)) (PreH6 : (eliminate_xn cnt l b )) (PreH7 : (form_BP up lo re b )) (PreH8 : (cnt >= 1)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= n)) (PreH11 : (n >= 1)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n <= (INT_MAX - 1 ))) (PreH14 : (BP0 <> 0)) (PreH15 : (pr <> 0)),
  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> retval)
|--
  “ ((cnt - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cnt - 1 )) ”
.

Definition real_shadow_safety_wit_12 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (retval: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X )) (PreH2 : (generate_new_constraints cnt up lo l4 )) (PreH3 : (l3 = ((@app Constraint) (l4) (re)))) (PreH4 : (BP0_remain <> 0)) (PreH5 : (BP0_remain <> 0)) (PreH6 : (eliminate_xn cnt l b )) (PreH7 : (form_BP up lo re b )) (PreH8 : (cnt >= 1)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= n)) (PreH11 : (n >= 1)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n <= (INT_MAX - 1 ))) (PreH14 : (BP0 <> 0)) (PreH15 : (pr <> 0)),
  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> retval)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition real_shadow_safety_wit_13 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (retval: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X )) (PreH2 : (generate_new_constraints cnt up lo l4 )) (PreH3 : (l3 = ((@app Constraint) (l4) (re)))) (PreH4 : (BP0_lower <> 0)) (PreH5 : (BP0_remain = 0)) (PreH6 : (BP0_upper <> 0)) (PreH7 : (BP0_remain = 0)) (PreH8 : (eliminate_xn cnt l b )) (PreH9 : (form_BP up lo re b )) (PreH10 : (cnt >= 1)) (PreH11 : (0 <= cnt)) (PreH12 : (cnt <= n)) (PreH13 : (n >= 1)) (PreH14 : (n <= INT_MAX)) (PreH15 : (n <= (INT_MAX - 1 ))) (PreH16 : (BP0 <> 0)) (PreH17 : (pr <> 0)),
  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> retval)
|--
  “ ((cnt - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cnt - 1 )) ”
.

Definition real_shadow_safety_wit_14 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (retval: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X )) (PreH2 : (generate_new_constraints cnt up lo l4 )) (PreH3 : (l3 = ((@app Constraint) (l4) (re)))) (PreH4 : (BP0_lower <> 0)) (PreH5 : (BP0_remain = 0)) (PreH6 : (BP0_upper <> 0)) (PreH7 : (BP0_remain = 0)) (PreH8 : (eliminate_xn cnt l b )) (PreH9 : (form_BP up lo re b )) (PreH10 : (cnt >= 1)) (PreH11 : (0 <= cnt)) (PreH12 : (cnt <= n)) (PreH13 : (n >= 1)) (PreH14 : (n <= INT_MAX)) (PreH15 : (n <= (INT_MAX - 1 ))) (PreH16 : (BP0 <> 0)) (PreH17 : (pr <> 0)),
  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> retval)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition real_shadow_entail_wit_1 :=
(
forall (p1: Z) (l1: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_prog (n) (l1)) X )) (PreH2 : (BP0 <> 0)) (PreH3 : (pr <> 0)) (PreH4 : (n >= 1)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n <= (INT_MAX - 1 ))) (PreH7 : (BP0_upper = 0)) (PreH8 : (BP0_lower = 0)) (PreH9 : (BP0_remain = 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )
|--
  EX (l: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_loop_prog (n) (l)) X ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p1)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList p1 (n + 1 ) l )
) \/
(
forall (l1: (@list Constraint)) (BP0: Z) (pr: Z) (n: Z) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0 <> 0)) (PreH2 : (pr <> 0)) (PreH3 : (n >= 1)) (PreH4 : (n <= INT_MAX)) (PreH5 : (n <= (INT_MAX - 1 ))) (PreH6 : (BP0_upper = 0)) (PreH7 : (BP0_lower = 0)) (PreH8 : (BP0_remain = 0)),
  TT && emp 
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (real_shadow_prog (n) (l1)) (real_shadow_loop_prog (n) (l1)) ) ”
  &&  emp
).

Definition real_shadow_entail_wit_1_split_goal_1 :=
forall (l1: (@list Constraint)) (BP0: Z) (pr: Z) (n: Z) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0 <> 0)) (PreH2 : (pr <> 0)) (PreH3 : (n >= 1)) (PreH4 : (n <= INT_MAX)) (PreH5 : (n <= (INT_MAX - 1 ))) (PreH6 : (BP0_upper = 0)) (PreH7 : (BP0_lower = 0)) (PreH8 : (BP0_remain = 0)),
  ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (real_shadow_prog (n) (l1)) (real_shadow_loop_prog (n) (l1)) )
.

Definition real_shadow_entail_wit_2_1 :=
(
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (retval: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X )) (PreH2 : (generate_new_constraints cnt up lo l4 )) (PreH3 : (l3 = ((@app Constraint) (l4) (re)))) (PreH4 : (BP0_remain <> 0)) (PreH5 : (BP0_remain <> 0)) (PreH6 : (eliminate_xn cnt l b )) (PreH7 : (form_BP up lo re b )) (PreH8 : (cnt >= 1)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= n)) (PreH11 : (n >= 1)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n <= (INT_MAX - 1 ))) (PreH14 : (BP0 <> 0)) (PreH15 : (pr <> 0)),
  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
|--
  EX (l_2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_loop_prog ((cnt - 1 )) (l_2)) X ) ”
  &&  “ (0 <= (cnt - 1 )) ”
  &&  “ ((cnt - 1 ) <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p1)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList retval (n + 1 ) l_2 )
) \/
(
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_remain: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : (generate_new_constraints cnt up lo l4 )) (PreH2 : (l3 = ((@app Constraint) (l4) (re)))) (PreH3 : (BP0_remain <> 0)) (PreH4 : (BP0_remain <> 0)) (PreH5 : (eliminate_xn cnt l b )) (PreH6 : (form_BP up lo re b )) (PreH7 : (cnt >= 1)) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= n)) (PreH10 : (n >= 1)) (PreH11 : (n <= INT_MAX)) (PreH12 : (n <= (INT_MAX - 1 ))) (PreH13 : (BP0 <> 0)) (PreH14 : (pr <> 0)),
  TT && emp 
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) (real_shadow_loop_prog ((cnt - 1 )) (l3)) ) ”
  &&  emp
).

Definition real_shadow_entail_wit_2_1_split_goal_1 :=
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_remain: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : (generate_new_constraints cnt up lo l4 )) (PreH2 : (l3 = ((@app Constraint) (l4) (re)))) (PreH3 : (BP0_remain <> 0)) (PreH4 : (BP0_remain <> 0)) (PreH5 : (eliminate_xn cnt l b )) (PreH6 : (form_BP up lo re b )) (PreH7 : (cnt >= 1)) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= n)) (PreH10 : (n >= 1)) (PreH11 : (n <= INT_MAX)) (PreH12 : (n <= (INT_MAX - 1 ))) (PreH13 : (BP0 <> 0)) (PreH14 : (pr <> 0)),
  ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) (real_shadow_loop_prog ((cnt - 1 )) (l3)) )
.

Definition real_shadow_entail_wit_2_2 :=
(
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (retval: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X )) (PreH2 : (generate_new_constraints cnt up lo l4 )) (PreH3 : (l3 = ((@app Constraint) (l4) (re)))) (PreH4 : (BP0_lower <> 0)) (PreH5 : (BP0_remain = 0)) (PreH6 : (BP0_upper <> 0)) (PreH7 : (BP0_remain = 0)) (PreH8 : (eliminate_xn cnt l b )) (PreH9 : (form_BP up lo re b )) (PreH10 : (cnt >= 1)) (PreH11 : (0 <= cnt)) (PreH12 : (cnt <= n)) (PreH13 : (n >= 1)) (PreH14 : (n <= INT_MAX)) (PreH15 : (n <= (INT_MAX - 1 ))) (PreH16 : (BP0 <> 0)) (PreH17 : (pr <> 0)),
  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
|--
  EX (l_2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_loop_prog ((cnt - 1 )) (l_2)) X ) ”
  &&  “ (0 <= (cnt - 1 )) ”
  &&  “ ((cnt - 1 ) <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p1)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList retval (n + 1 ) l_2 )
) \/
(
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : (generate_new_constraints cnt up lo l4 )) (PreH2 : (l3 = ((@app Constraint) (l4) (re)))) (PreH3 : (BP0_lower <> 0)) (PreH4 : (BP0_remain = 0)) (PreH5 : (BP0_upper <> 0)) (PreH6 : (BP0_remain = 0)) (PreH7 : (eliminate_xn cnt l b )) (PreH8 : (form_BP up lo re b )) (PreH9 : (cnt >= 1)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= n)) (PreH12 : (n >= 1)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n <= (INT_MAX - 1 ))) (PreH15 : (BP0 <> 0)) (PreH16 : (pr <> 0)),
  TT && emp 
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) (real_shadow_loop_prog ((cnt - 1 )) (l3)) ) ”
  &&  emp
).

Definition real_shadow_entail_wit_2_2_split_goal_1 :=
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : (generate_new_constraints cnt up lo l4 )) (PreH2 : (l3 = ((@app Constraint) (l4) (re)))) (PreH3 : (BP0_lower <> 0)) (PreH4 : (BP0_remain = 0)) (PreH5 : (BP0_upper <> 0)) (PreH6 : (BP0_remain = 0)) (PreH7 : (eliminate_xn cnt l b )) (PreH8 : (form_BP up lo re b )) (PreH9 : (cnt >= 1)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= n)) (PreH12 : (n >= 1)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n <= (INT_MAX - 1 ))) (PreH15 : (BP0 <> 0)) (PreH16 : (pr <> 0)),
  ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) (real_shadow_loop_prog ((cnt - 1 )) (l3)) )
.

Definition real_shadow_return_wit_1 :=
(
forall (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_lower = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : (BP0_upper <> 0)) (PreH4 : (BP0_remain = 0)) (PreH5 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH6 : (eliminate_xn cnt l b )) (PreH7 : (form_BP up lo re b )) (PreH8 : (cnt >= 1)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= n)) (PreH11 : (n >= 1)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n <= (INT_MAX - 1 ))) (PreH14 : (BP0 <> 0)) (PreH15 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((pr) # Ptr  |-> 0)
|--
  EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
) \/
(
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_lower = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : (BP0_upper <> 0)) (PreH4 : (BP0_remain = 0)) (PreH5 : (eliminate_xn cnt l b )) (PreH6 : (form_BP up lo re b )) (PreH7 : (cnt >= 1)) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= n)) (PreH10 : (n >= 1)) (PreH11 : (n <= INT_MAX)) (PreH12 : (n <= (INT_MAX - 1 ))) (PreH13 : (BP0 <> 0)) (PreH14 : (pr <> 0)),
  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList BP0_remain (n + 1 ) re )
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) ((@nil Constraint))) ) ”
  &&  emp
).

Definition real_shadow_return_wit_1_split_goal_1 :=
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_lower = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : (BP0_upper <> 0)) (PreH4 : (BP0_remain = 0)) (PreH5 : (eliminate_xn cnt l b )) (PreH6 : (form_BP up lo re b )) (PreH7 : (cnt >= 1)) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= n)) (PreH10 : (n >= 1)) (PreH11 : (n <= INT_MAX)) (PreH12 : (n <= (INT_MAX - 1 ))) (PreH13 : (BP0 <> 0)) (PreH14 : (pr <> 0)),
  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList BP0_remain (n + 1 ) re )
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) ((@nil Constraint))) ) ”
.

Definition real_shadow_return_wit_1_split_goal_spatial :=
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_lower = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : (BP0_upper <> 0)) (PreH4 : (BP0_remain = 0)) (PreH5 : (eliminate_xn cnt l b )) (PreH6 : (form_BP up lo re b )) (PreH7 : (cnt >= 1)) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= n)) (PreH10 : (n >= 1)) (PreH11 : (n <= INT_MAX)) (PreH12 : (n <= (INT_MAX - 1 ))) (PreH13 : (BP0 <> 0)) (PreH14 : (pr <> 0)),
  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList BP0_remain (n + 1 ) re )
|--
  TT && emp 
.

Definition real_shadow_return_wit_2 :=
(
forall (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_upper = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH4 : (eliminate_xn cnt l b )) (PreH5 : (form_BP up lo re b )) (PreH6 : (cnt >= 1)) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= n)) (PreH9 : (n >= 1)) (PreH10 : (n <= INT_MAX)) (PreH11 : (n <= (INT_MAX - 1 ))) (PreH12 : (BP0 <> 0)) (PreH13 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((pr) # Ptr  |-> 0)
|--
  EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
) \/
(
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_remain: Z)  (PreH1 : (BP0_upper = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : (eliminate_xn cnt l b )) (PreH4 : (form_BP up lo re b )) (PreH5 : (cnt >= 1)) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= n)) (PreH8 : (n >= 1)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n <= (INT_MAX - 1 ))) (PreH11 : (BP0 <> 0)) (PreH12 : (pr <> 0)),
  (InequList BP0_upper (n + 1 ) up )
  **  (InequList BP0_remain (n + 1 ) re )
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) ((@nil Constraint))) ) ”
  &&  emp
).

Definition real_shadow_return_wit_2_split_goal_1 :=
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_remain: Z)  (PreH1 : (BP0_upper = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : (eliminate_xn cnt l b )) (PreH4 : (form_BP up lo re b )) (PreH5 : (cnt >= 1)) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= n)) (PreH8 : (n >= 1)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n <= (INT_MAX - 1 ))) (PreH11 : (BP0 <> 0)) (PreH12 : (pr <> 0)),
  (InequList BP0_upper (n + 1 ) up )
  **  (InequList BP0_remain (n + 1 ) re )
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) ((@nil Constraint))) ) ”
.

Definition real_shadow_return_wit_2_split_goal_spatial :=
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_remain: Z)  (PreH1 : (BP0_upper = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : (eliminate_xn cnt l b )) (PreH4 : (form_BP up lo re b )) (PreH5 : (cnt >= 1)) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= n)) (PreH8 : (n >= 1)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n <= (INT_MAX - 1 ))) (PreH11 : (BP0 <> 0)) (PreH12 : (pr <> 0)),
  (InequList BP0_upper (n + 1 ) up )
  **  (InequList BP0_remain (n + 1 ) re )
|--
  TT && emp 
.

Definition real_shadow_return_wit_3 :=
(
forall (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z)  (PreH1 : (cnt < 1)) (PreH2 : ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_loop_prog (cnt) (l)) X )) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= n)) (PreH5 : (n >= 1)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n <= (INT_MAX - 1 ))) (PreH8 : (BP0 <> 0)) (PreH9 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> r)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r (n + 1 ) l )
|--
  EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
) \/
(
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z)  (PreH1 : (cnt < 1)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= n)) (PreH4 : (n >= 1)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n <= (INT_MAX - 1 ))) (PreH7 : (BP0 <> 0)) (PreH8 : (pr <> 0)),
  TT && emp 
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (real_shadow_loop_prog (cnt) (l)) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l)) ) ”
  &&  emp
).

Definition real_shadow_return_wit_3_split_goal_1 :=
forall (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z)  (PreH1 : (cnt < 1)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= n)) (PreH4 : (n >= 1)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n <= (INT_MAX - 1 ))) (PreH7 : (BP0 <> 0)) (PreH8 : (pr <> 0)),
  ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (real_shadow_loop_prog (cnt) (l)) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l)) )
.

Definition real_shadow_partial_solve_wit_1_pure :=
(
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z)  (PreH1 : (cnt >= 1)) (PreH2 : ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_loop_prog (cnt) (l)) X )) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= n)) (PreH5 : (n >= 1)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n <= (INT_MAX - 1 ))) (PreH8 : (BP0 <> 0)) (PreH9 : (pr <> 0)),
  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  (InequList r (n + 1 ) l )
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (real_shadow_loop_prog (cnt) (l)) ((@Monad.bind ( MonadErr.M  unit) _ BP (@list Constraint)) ((eliminate_prog (cnt) (l))) ((real_shadow_after_eliminate (cnt)))) ) ”
) \/
(
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z)  (PreH1 : (cnt <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (cnt >= INT_MIN)) (PreH4 : (cnt >= 1)) (PreH5 : ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_loop_prog (cnt) (l)) X )) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= n)) (PreH8 : (n >= 1)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n <= (INT_MAX - 1 ))) (PreH11 : (BP0 <> 0)) (PreH12 : (pr <> 0)),
  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  (InequList r (n + 1 ) l )
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (real_shadow_loop_prog (cnt) (l)) ((@Monad.bind ( MonadErr.M  unit) _ BP (@list Constraint)) ((eliminate_prog (cnt) (l))) ((real_shadow_after_eliminate (cnt)))) ) ”
).

Definition real_shadow_partial_solve_wit_1_pure_split_goal_1 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z)  (PreH1 : (cnt <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (cnt >= INT_MIN)) (PreH4 : (cnt >= 1)) (PreH5 : ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_loop_prog (cnt) (l)) X )) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= n)) (PreH8 : (n >= 1)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n <= (INT_MAX - 1 ))) (PreH11 : (BP0 <> 0)) (PreH12 : (pr <> 0)),
  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  (InequList r (n + 1 ) l )
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) (real_shadow_loop_prog (cnt) (l)) ((@Monad.bind ( MonadErr.M  unit) _ BP (@list Constraint)) ((eliminate_prog (cnt) (l))) ((real_shadow_after_eliminate (cnt)))) ) ”
.

Definition real_shadow_partial_solve_wit_1_aux :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z)  (PreH1 : (cnt >= 1)) (PreH2 : ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_loop_prog (cnt) (l)) X )) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= n)) (PreH5 : (n >= 1)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n <= (INT_MAX - 1 ))) (PreH8 : (BP0 <> 0)) (PreH9 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p1)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r (n + 1 ) l )
|--
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ BP (@list Constraint)) ((eliminate_prog (cnt) (l))) ((real_shadow_after_eliminate (cnt)))) X ) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < (n + 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (cnt >= 1) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r (n + 1 ) l )
  **  ((pr) # Ptr  |-> p1)
.

Definition real_shadow_partial_solve_wit_1 := real_shadow_partial_solve_wit_1_pure -> real_shadow_partial_solve_wit_1_aux.

Definition real_shadow_partial_solve_wit_2 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_upper = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH4 : (eliminate_xn cnt l b )) (PreH5 : (form_BP up lo re b )) (PreH6 : (cnt >= 1)) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= n)) (PreH9 : (n >= 1)) (PreH10 : (n <= INT_MAX)) (PreH11 : (n <= (INT_MAX - 1 ))) (PreH12 : (BP0 <> 0)) (PreH13 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((pr) # Ptr  |-> p1)
|--
  “ (BP0_upper = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X ) ”
  &&  “ (eliminate_xn cnt l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (cnt >= 1) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  (InequList BP0_lower (n + 1 ) lo )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((pr) # Ptr  |-> p1)
.

Definition real_shadow_partial_solve_wit_3 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_lower = 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : (BP0_upper <> 0)) (PreH4 : (BP0_remain = 0)) (PreH5 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH6 : (eliminate_xn cnt l b )) (PreH7 : (form_BP up lo re b )) (PreH8 : (cnt >= 1)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= n)) (PreH11 : (n >= 1)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n <= (INT_MAX - 1 ))) (PreH14 : (BP0 <> 0)) (PreH15 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((pr) # Ptr  |-> p1)
|--
  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  “ (BP0_upper <> 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X ) ”
  &&  “ (eliminate_xn cnt l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (cnt >= 1) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  (InequList BP0_upper (n + 1 ) up )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((pr) # Ptr  |-> p1)
.

Definition real_shadow_partial_solve_wit_4_pure :=
(
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_remain <> 0)) (PreH2 : (BP0_remain <> 0)) (PreH3 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH4 : (eliminate_xn cnt l b )) (PreH5 : (form_BP up lo re b )) (PreH6 : (cnt >= 1)) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= n)) (PreH9 : (n >= 1)) (PreH10 : (n <= INT_MAX)) (PreH11 : (n <= (INT_MAX - 1 ))) (PreH12 : (BP0 <> 0)) (PreH13 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (InequList_nth_neg cnt lo ) ”
  &&  “ (InequList_nth_pos cnt up ) ”
  &&  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraint_list_prog (cnt) (up) (lo) (re))) ((real_shadow_after_generate (cnt)))) ) ”
) \/
(
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (cnt <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (cnt >= INT_MIN)) (PreH4 : (BP0_remain <> 0)) (PreH5 : (BP0_remain <> 0)) (PreH6 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH7 : (eliminate_xn cnt l b )) (PreH8 : (form_BP up lo re b )) (PreH9 : (cnt >= 1)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= n)) (PreH12 : (n >= 1)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n <= (INT_MAX - 1 ))) (PreH15 : (BP0 <> 0)) (PreH16 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraint_list_prog (cnt) (up) (lo) (re))) ((real_shadow_after_generate (cnt)))) ) ”
  &&  “ (InequList_nth_pos cnt up ) ”
  &&  “ (InequList_nth_neg cnt lo ) ”
).

Definition real_shadow_partial_solve_wit_4_pure_split_goal_1 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (cnt <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (cnt >= INT_MIN)) (PreH4 : (BP0_remain <> 0)) (PreH5 : (BP0_remain <> 0)) (PreH6 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH7 : (eliminate_xn cnt l b )) (PreH8 : (form_BP up lo re b )) (PreH9 : (cnt >= 1)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= n)) (PreH12 : (n >= 1)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n <= (INT_MAX - 1 ))) (PreH15 : (BP0 <> 0)) (PreH16 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraint_list_prog (cnt) (up) (lo) (re))) ((real_shadow_after_generate (cnt)))) ) ”
.

Definition real_shadow_partial_solve_wit_4_pure_split_goal_2 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (cnt <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (cnt >= INT_MIN)) (PreH4 : (BP0_remain <> 0)) (PreH5 : (BP0_remain <> 0)) (PreH6 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH7 : (eliminate_xn cnt l b )) (PreH8 : (form_BP up lo re b )) (PreH9 : (cnt >= 1)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= n)) (PreH12 : (n >= 1)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n <= (INT_MAX - 1 ))) (PreH15 : (BP0 <> 0)) (PreH16 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (InequList_nth_pos cnt up ) ”
.

Definition real_shadow_partial_solve_wit_4_pure_split_goal_3 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (cnt <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (cnt >= INT_MIN)) (PreH4 : (BP0_remain <> 0)) (PreH5 : (BP0_remain <> 0)) (PreH6 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH7 : (eliminate_xn cnt l b )) (PreH8 : (form_BP up lo re b )) (PreH9 : (cnt >= 1)) (PreH10 : (0 <= cnt)) (PreH11 : (cnt <= n)) (PreH12 : (n >= 1)) (PreH13 : (n <= INT_MAX)) (PreH14 : (n <= (INT_MAX - 1 ))) (PreH15 : (BP0 <> 0)) (PreH16 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (InequList_nth_neg cnt lo ) ”
.

Definition real_shadow_partial_solve_wit_4_aux :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_remain <> 0)) (PreH2 : (BP0_remain <> 0)) (PreH3 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH4 : (eliminate_xn cnt l b )) (PreH5 : (form_BP up lo re b )) (PreH6 : (cnt >= 1)) (PreH7 : (0 <= cnt)) (PreH8 : (cnt <= n)) (PreH9 : (n >= 1)) (PreH10 : (n <= INT_MAX)) (PreH11 : (n <= (INT_MAX - 1 ))) (PreH12 : (BP0 <> 0)) (PreH13 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((pr) # Ptr  |-> p1)
|--
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraint_list_prog (cnt) (up) (lo) (re))) ((real_shadow_after_generate (cnt)))) X ) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < (n + 1 )) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (InequList_nth_pos cnt up ) ”
  &&  “ (InequList_nth_neg cnt lo ) ”
  &&  “ (BP0_remain <> 0) ”
  &&  “ (BP0_remain <> 0) ”
  &&  “ (eliminate_xn cnt l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (cnt >= 1) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  (InequList BP0_upper (n + 1 ) up )
  **  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
.

Definition real_shadow_partial_solve_wit_4 := real_shadow_partial_solve_wit_4_pure -> real_shadow_partial_solve_wit_4_aux.

Definition real_shadow_partial_solve_wit_5_pure :=
(
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_lower <> 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : (BP0_upper <> 0)) (PreH4 : (BP0_remain = 0)) (PreH5 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH6 : (eliminate_xn cnt l b )) (PreH7 : (form_BP up lo re b )) (PreH8 : (cnt >= 1)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= n)) (PreH11 : (n >= 1)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n <= (INT_MAX - 1 ))) (PreH14 : (BP0 <> 0)) (PreH15 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (InequList_nth_neg cnt lo ) ”
  &&  “ (InequList_nth_pos cnt up ) ”
  &&  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraint_list_prog (cnt) (up) (lo) (re))) ((real_shadow_after_generate (cnt)))) ) ”
) \/
(
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (cnt <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (cnt >= INT_MIN)) (PreH4 : (BP0_lower <> 0)) (PreH5 : (BP0_remain = 0)) (PreH6 : (BP0_upper <> 0)) (PreH7 : (BP0_remain = 0)) (PreH8 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH9 : (eliminate_xn cnt l b )) (PreH10 : (form_BP up lo re b )) (PreH11 : (cnt >= 1)) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= n)) (PreH14 : (n >= 1)) (PreH15 : (n <= INT_MAX)) (PreH16 : (n <= (INT_MAX - 1 ))) (PreH17 : (BP0 <> 0)) (PreH18 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraint_list_prog (cnt) (up) (lo) (re))) ((real_shadow_after_generate (cnt)))) ) ”
  &&  “ (InequList_nth_pos cnt up ) ”
  &&  “ (InequList_nth_neg cnt lo ) ”
).

Definition real_shadow_partial_solve_wit_5_pure_split_goal_1 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (cnt <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (cnt >= INT_MIN)) (PreH4 : (BP0_lower <> 0)) (PreH5 : (BP0_remain = 0)) (PreH6 : (BP0_upper <> 0)) (PreH7 : (BP0_remain = 0)) (PreH8 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH9 : (eliminate_xn cnt l b )) (PreH10 : (form_BP up lo re b )) (PreH11 : (cnt >= 1)) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= n)) (PreH14 : (n >= 1)) (PreH15 : (n <= INT_MAX)) (PreH16 : (n <= (INT_MAX - 1 ))) (PreH17 : (BP0 <> 0)) (PreH18 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ ((@equiv (@ MonadErr.M  unit (@list Constraint)) _) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraint_list_prog (cnt) (up) (lo) (re))) ((real_shadow_after_generate (cnt)))) ) ”
.

Definition real_shadow_partial_solve_wit_5_pure_split_goal_2 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (cnt <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (cnt >= INT_MIN)) (PreH4 : (BP0_lower <> 0)) (PreH5 : (BP0_remain = 0)) (PreH6 : (BP0_upper <> 0)) (PreH7 : (BP0_remain = 0)) (PreH8 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH9 : (eliminate_xn cnt l b )) (PreH10 : (form_BP up lo re b )) (PreH11 : (cnt >= 1)) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= n)) (PreH14 : (n >= 1)) (PreH15 : (n <= INT_MAX)) (PreH16 : (n <= (INT_MAX - 1 ))) (PreH17 : (BP0 <> 0)) (PreH18 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (InequList_nth_pos cnt up ) ”
.

Definition real_shadow_partial_solve_wit_5_pure_split_goal_3 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (r: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (cnt <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (cnt >= INT_MIN)) (PreH4 : (BP0_lower <> 0)) (PreH5 : (BP0_remain = 0)) (PreH6 : (BP0_upper <> 0)) (PreH7 : (BP0_remain = 0)) (PreH8 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH9 : (eliminate_xn cnt l b )) (PreH10 : (form_BP up lo re b )) (PreH11 : (cnt >= 1)) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= n)) (PreH14 : (n >= 1)) (PreH15 : (n <= INT_MAX)) (PreH16 : (n <= (INT_MAX - 1 ))) (PreH17 : (BP0 <> 0)) (PreH18 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p1)
  **  ((( &( "r" ) )) # Ptr  |-> r)
|--
  “ (InequList_nth_neg cnt lo ) ”
.

Definition real_shadow_partial_solve_wit_5_aux :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (BP0_lower <> 0)) (PreH2 : (BP0_remain = 0)) (PreH3 : (BP0_upper <> 0)) (PreH4 : (BP0_remain = 0)) (PreH5 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_eliminate (cnt))) (b)) X )) (PreH6 : (eliminate_xn cnt l b )) (PreH7 : (form_BP up lo re b )) (PreH8 : (cnt >= 1)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= n)) (PreH11 : (n >= 1)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n <= (INT_MAX - 1 ))) (PreH14 : (BP0 <> 0)) (PreH15 : (pr <> 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper (n + 1 ) up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower (n + 1 ) lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((pr) # Ptr  |-> p1)
|--
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (@list Constraint)) ((generate_new_constraint_list_prog (cnt) (up) (lo) (re))) ((real_shadow_after_generate (cnt)))) X ) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < (n + 1 )) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (InequList_nth_pos cnt up ) ”
  &&  “ (InequList_nth_neg cnt lo ) ”
  &&  “ (BP0_lower <> 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  “ (BP0_upper <> 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  “ (eliminate_xn cnt l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (cnt >= 1) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  (InequList BP0_upper (n + 1 ) up )
  **  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList BP0_remain (n + 1 ) re )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
.

Definition real_shadow_partial_solve_wit_5 := real_shadow_partial_solve_wit_5_pure -> real_shadow_partial_solve_wit_5_aux.

Definition real_shadow_partial_solve_wit_6 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (retval: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X )) (PreH2 : (generate_new_constraints cnt up lo l4 )) (PreH3 : (l3 = ((@app Constraint) (l4) (re)))) (PreH4 : (BP0_remain <> 0)) (PreH5 : (BP0_remain <> 0)) (PreH6 : (eliminate_xn cnt l b )) (PreH7 : (form_BP up lo re b )) (PreH8 : (cnt >= 1)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= n)) (PreH11 : (n >= 1)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n <= (INT_MAX - 1 ))) (PreH14 : (BP0 <> 0)) (PreH15 : (pr <> 0)),
  (InequList BP0_upper (n + 1 ) up )
  **  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
|--
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X ) ”
  &&  “ (generate_new_constraints cnt up lo l4 ) ”
  &&  “ (l3 = ((@app Constraint) (l4) (re))) ”
  &&  “ (BP0_remain <> 0) ”
  &&  “ (BP0_remain <> 0) ”
  &&  “ (eliminate_xn cnt l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (cnt >= 1) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  (InequList BP0_upper (n + 1 ) up )
  **  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
.

Definition real_shadow_partial_solve_wit_7 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (retval: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X )) (PreH2 : (generate_new_constraints cnt up lo l4 )) (PreH3 : (l3 = ((@app Constraint) (l4) (re)))) (PreH4 : (BP0_lower <> 0)) (PreH5 : (BP0_remain = 0)) (PreH6 : (BP0_upper <> 0)) (PreH7 : (BP0_remain = 0)) (PreH8 : (eliminate_xn cnt l b )) (PreH9 : (form_BP up lo re b )) (PreH10 : (cnt >= 1)) (PreH11 : (0 <= cnt)) (PreH12 : (cnt <= n)) (PreH13 : (n >= 1)) (PreH14 : (n <= INT_MAX)) (PreH15 : (n <= (INT_MAX - 1 ))) (PreH16 : (BP0 <> 0)) (PreH17 : (pr <> 0)),
  (InequList BP0_upper (n + 1 ) up )
  **  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
|--
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X ) ”
  &&  “ (generate_new_constraints cnt up lo l4 ) ”
  &&  “ (l3 = ((@app Constraint) (l4) (re))) ”
  &&  “ (BP0_lower <> 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  “ (BP0_upper <> 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  “ (eliminate_xn cnt l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (cnt >= 1) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  (InequList BP0_upper (n + 1 ) up )
  **  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
.

Definition real_shadow_partial_solve_wit_8 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (retval: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X )) (PreH2 : (generate_new_constraints cnt up lo l4 )) (PreH3 : (l3 = ((@app Constraint) (l4) (re)))) (PreH4 : (BP0_remain <> 0)) (PreH5 : (BP0_remain <> 0)) (PreH6 : (eliminate_xn cnt l b )) (PreH7 : (form_BP up lo re b )) (PreH8 : (cnt >= 1)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= n)) (PreH11 : (n >= 1)) (PreH12 : (n <= INT_MAX)) (PreH13 : (n <= (INT_MAX - 1 ))) (PreH14 : (BP0 <> 0)) (PreH15 : (pr <> 0)),
  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
|--
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X ) ”
  &&  “ (generate_new_constraints cnt up lo l4 ) ”
  &&  “ (l3 = ((@app Constraint) (l4) (re))) ”
  &&  “ (BP0_remain <> 0) ”
  &&  “ (BP0_remain <> 0) ”
  &&  “ (eliminate_xn cnt l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (cnt >= 1) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
.

Definition real_shadow_partial_solve_wit_9 :=
forall (p1: Z) (X: ((@list Constraint) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l: (@list Constraint)) (cnt: Z) (b: BP) (up: (@list Constraint)) (lo: (@list Constraint)) (re: (@list Constraint)) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (retval: Z) (l3: (@list Constraint)) (l4: (@list Constraint))  (PreH1 : ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X )) (PreH2 : (generate_new_constraints cnt up lo l4 )) (PreH3 : (l3 = ((@app Constraint) (l4) (re)))) (PreH4 : (BP0_lower <> 0)) (PreH5 : (BP0_remain = 0)) (PreH6 : (BP0_upper <> 0)) (PreH7 : (BP0_remain = 0)) (PreH8 : (eliminate_xn cnt l b )) (PreH9 : (form_BP up lo re b )) (PreH10 : (cnt >= 1)) (PreH11 : (0 <= cnt)) (PreH12 : (cnt <= n)) (PreH13 : (n >= 1)) (PreH14 : (n <= INT_MAX)) (PreH15 : (n <= (INT_MAX - 1 ))) (PreH16 : (BP0 <> 0)) (PreH17 : (pr <> 0)),
  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
|--
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (@list Constraint))) ((real_shadow_after_generate (cnt))) (l3)) X ) ”
  &&  “ (generate_new_constraints cnt up lo l4 ) ”
  &&  “ (l3 = ((@app Constraint) (l4) (re))) ”
  &&  “ (BP0_lower <> 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  “ (BP0_upper <> 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  “ (eliminate_xn cnt l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (cnt >= 1) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= n) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  (InequList BP0_lower (n + 1 ) lo )
  **  (InequList retval (n + 1 ) l3 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
.

(*----- Function lia_deduction -----*)

Definition lia_deduction_safety_wit_1 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z)  (PreH1 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH2 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH3 : (BP0 <> 0)) (PreH4 : (pr <> 0)) (PreH5 : (n >= 1)) (PreH6 : (n <= (INT_MAX - 1 ))),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (InequList_seg p2 p (n + 1 ) l_done )
  **  (InequList p (n + 1 ) l_todo )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lia_deduction_safety_wit_2 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : ((coef_Znth (0) (x) (0)) < 0)) (PreH2 : (retval = (-1))) (PreH3 : (h <> 0)) (PreH4 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH5 : (p <> 0)) (PreH6 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH7 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH8 : (BP0 <> 0)) (PreH9 : (pr <> 0)) (PreH10 : (n >= 1)) (PreH11 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lia_deduction_safety_wit_3 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : ((coef_Znth (0) (x) (0)) = 0)) (PreH2 : (retval = 0)) (PreH3 : (h <> 0)) (PreH4 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH5 : (p <> 0)) (PreH6 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH7 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH8 : (BP0 <> 0)) (PreH9 : (pr <> 0)) (PreH10 : (n >= 1)) (PreH11 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lia_deduction_safety_wit_4 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : ((coef_Znth (0) (x) (0)) > 0)) (PreH2 : (retval = 1)) (PreH3 : (h <> 0)) (PreH4 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH5 : (p <> 0)) (PreH6 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH7 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH8 : (BP0 <> 0)) (PreH9 : (pr <> 0)) (PreH10 : (n >= 1)) (PreH11 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lia_deduction_safety_wit_5 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : ((coef_Znth (0) (x) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (h <> 0)) (PreH5 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (p <> 0)) (PreH7 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH8 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH9 : (BP0 <> 0)) (PreH10 : (pr <> 0)) (PreH11 : (n >= 1)) (PreH12 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  “ False ”
.

Definition lia_deduction_safety_wit_6 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : ((coef_Znth (0) (x) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (h <> 0)) (PreH5 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (p <> 0)) (PreH7 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH8 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH9 : (BP0 <> 0)) (PreH10 : (pr <> 0)) (PreH11 : (n >= 1)) (PreH12 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  “ False ”
.

Definition lia_deduction_safety_wit_7 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : ((coef_Znth (0) (x) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (h <> 0)) (PreH5 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (p <> 0)) (PreH7 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH8 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH9 : (BP0 <> 0)) (PreH10 : (pr <> 0)) (PreH11 : (n >= 1)) (PreH12 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  “ False ”
.

Definition lia_deduction_safety_wit_8 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l2: (@list Constraint)) (p2: Z) (p: Z)  (PreH1 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2)))) X )) (PreH2 : (p <> 0)) (PreH3 : (BP0 <> 0)) (PreH4 : (pr <> 0)) (PreH5 : (n >= 1)) (PreH6 : (n <= (INT_MAX - 1 ))),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lia_deduction_safety_wit_9 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z)  (PreH1 : (p = 0)) (PreH2 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH3 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH4 : (BP0 <> 0)) (PreH5 : (pr <> 0)) (PreH6 : (n >= 1)) (PreH7 : (n <= (INT_MAX - 1 ))),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (InequList_seg p2 p (n + 1 ) l_done )
  **  (InequList p (n + 1 ) l_todo )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lia_deduction_entail_wit_1 :=
(
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (p2: Z) (l2: (@list Constraint))  (PreH1 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit (Z * (@list Constraint)))) (lia_deduction_after_real_shadow) (l2)) X )) (PreH2 : (BP0 <> 0)) (PreH3 : (pr <> 0)) (PreH4 : (n >= 1)) (PreH5 : (n <= (INT_MAX - 1 ))) (PreH6 : (BP0_upper = 0)) (PreH7 : (BP0_lower = 0)) (PreH8 : (BP0_remain = 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
|--
  EX (l_done: (@list Constraint))  (l_todo: (@list Constraint))  (l2_2: (@list Constraint))  (p2_2: Z) ,
  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2_2) (l_todo)) X ) ”
  &&  “ (l2_2 = ((@app Constraint) (l_done) (l_todo))) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList_seg p2_2 p2 (n + 1 ) l_done )
  **  (InequList p2 (n + 1 ) l_todo )
) \/
(
forall (BP0: Z) (pr: Z) (n: Z) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z) (p2: Z) (l2: (@list Constraint))  (PreH1 : (BP0 <> 0)) (PreH2 : (pr <> 0)) (PreH3 : (n >= 1)) (PreH4 : (n <= (INT_MAX - 1 ))) (PreH5 : (BP0_upper = 0)) (PreH6 : (BP0_lower = 0)) (PreH7 : (BP0_remain = 0)),
  TT && emp 
|--
  EX (l_done: (@list Constraint)) ,
  “ ((@equiv (@ MonadErr.M  unit (Z * (@list Constraint))) _) ((@applyf (@list Constraint) (@ MonadErr.M  unit (Z * (@list Constraint)))) (lia_deduction_after_real_shadow) (l2)) (lia_deduction_scan_from_false (((@app Constraint) (l_done) (l2))) (l2)) ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  (InequList_seg p2 p2 (n + 1 ) l_done )
).

Definition lia_deduction_entail_wit_2 :=
(
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : ((coef_Znth (0) (x) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (h <> 0)) (PreH5 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (p <> 0)) (PreH7 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH8 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH9 : (BP0 <> 0)) (PreH10 : (pr <> 0)) (PreH11 : (n >= 1)) (PreH12 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  EX (l2_2: (@list Constraint))  (p2_2: Z) ,
  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2_2)))) X ) ”
  &&  “ (p <> 0) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList p2_2 (n + 1 ) l2_2 )
) \/
(
forall (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : ((coef_Znth (0) (x) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (h <> 0)) (PreH5 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (p <> 0)) (PreH7 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH8 : (BP0 <> 0)) (PreH9 : (pr <> 0)) (PreH10 : (n >= 1)) (PreH11 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  EX (l2_2: (@list Constraint)) ,
  “ ((@equiv (@ MonadErr.M  unit (Z * (@list Constraint))) _) (lia_deduction_scan_from_false (l2) (l_todo)) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2_2)))) ) ”
  &&  “ (p <> 0) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  (InequList p2 (n + 1 ) l2_2 )
).

Definition lia_deduction_entail_wit_3_1 :=
(
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : ((coef_Znth (0) (x) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (h <> 0)) (PreH5 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (p <> 0)) (PreH7 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH8 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH9 : (BP0 <> 0)) (PreH10 : (pr <> 0)) (PreH11 : (n >= 1)) (PreH12 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  EX (l_done_2: (@list Constraint))  (l_todo_2: (@list Constraint))  (l2_2: (@list Constraint))  (p2_2: Z) ,
  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2_2) (l_todo_2)) X ) ”
  &&  “ (l2_2 = ((@app Constraint) (l_done_2) (l_todo_2))) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList_seg p2_2 y (n + 1 ) l_done_2 )
  **  (InequList y (n + 1 ) l_todo_2 )
) \/
(
forall (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : ((coef_Znth (0) (x) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (h <> 0)) (PreH5 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (p <> 0)) (PreH7 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH8 : (BP0 <> 0)) (PreH9 : (pr <> 0)) (PreH10 : (n >= 1)) (PreH11 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  EX (l_done_2: (@list Constraint)) ,
  “ ((@equiv (@ MonadErr.M  unit (Z * (@list Constraint))) _) (lia_deduction_scan_from_false (l2) (l_todo)) (lia_deduction_scan_from_false (((@app Constraint) (l_done_2) (l0))) (l0)) ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  (InequList_seg p2 y (n + 1 ) l_done_2 )
).

Definition lia_deduction_entail_wit_3_2 :=
(
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : ((coef_Znth (0) (x) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (h <> 0)) (PreH5 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (p <> 0)) (PreH7 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH8 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH9 : (BP0 <> 0)) (PreH10 : (pr <> 0)) (PreH11 : (n >= 1)) (PreH12 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  EX (l_done_2: (@list Constraint))  (l_todo_2: (@list Constraint))  (l2_2: (@list Constraint))  (p2_2: Z) ,
  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2_2) (l_todo_2)) X ) ”
  &&  “ (l2_2 = ((@app Constraint) (l_done_2) (l_todo_2))) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList_seg p2_2 y (n + 1 ) l_done_2 )
  **  (InequList y (n + 1 ) l_todo_2 )
) \/
(
forall (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : ((coef_Znth (0) (x) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (h <> 0)) (PreH5 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH6 : (p <> 0)) (PreH7 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH8 : (BP0 <> 0)) (PreH9 : (pr <> 0)) (PreH10 : (n >= 1)) (PreH11 : (n <= (INT_MAX - 1 ))),
  (mpz_coef_array h (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  EX (l_done_2: (@list Constraint)) ,
  “ ((@equiv (@ MonadErr.M  unit (Z * (@list Constraint))) _) (lia_deduction_scan_from_false (l2) (l_todo)) (lia_deduction_scan_from_false (((@app Constraint) (l_done_2) (l0))) (l0)) ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  (InequList_seg p2 y (n + 1 ) l_done_2 )
).

Definition lia_deduction_return_wit_1 :=
(
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z)  (PreH1 : (p = 0)) (PreH2 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH3 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH4 : (BP0 <> 0)) (PreH5 : (pr <> 0)) (PreH6 : (n >= 1)) (PreH7 : (n <= (INT_MAX - 1 ))),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList_seg p2 p (n + 1 ) l_done )
  **  (InequList p (n + 1 ) l_todo )
|--
  EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ (0 = 0) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (0) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
) \/
(
forall (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z)  (PreH1 : (p = 0)) (PreH2 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH3 : (BP0 <> 0)) (PreH4 : (pr <> 0)) (PreH5 : (n >= 1)) (PreH6 : (n <= (INT_MAX - 1 ))),
  (InequList_seg p2 p (n + 1 ) l_done )
  **  (InequList p (n + 1 ) l_todo )
|--
  EX (l2_2: (@list Constraint)) ,
  “ ((@equiv (@ MonadErr.M  unit (Z * (@list Constraint))) _) (lia_deduction_scan_from_false (l2) (l_todo)) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (0) (l2_2)))) ) ”
  &&  (InequList p2 (n + 1 ) l2_2 )
).

Definition lia_deduction_return_wit_2 :=
(
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l2: (@list Constraint)) (p2: Z) (p: Z)  (PreH1 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2)))) X )) (PreH2 : (p <> 0)) (PreH3 : (BP0 <> 0)) (PreH4 : (pr <> 0)) (PreH5 : (n >= 1)) (PreH6 : (n <= (INT_MAX - 1 ))),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
|--
  EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ (1 = 1) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
) \/
(
forall (BP0: Z) (pr: Z) (n: Z) (l2: (@list Constraint)) (p: Z)  (PreH1 : (p <> 0)) (PreH2 : (BP0 <> 0)) (PreH3 : (pr <> 0)) (PreH4 : (n >= 1)) (PreH5 : (n <= (INT_MAX - 1 ))),
  TT && emp 
|--
  EX (l2_2: (@list Constraint)) ,
  “ ((@equiv (@ MonadErr.M  unit (Z * (@list Constraint))) _) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2)))) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2_2)))) ) ”
  &&  emp
).

Definition lia_deduction_partial_solve_wit_1_pure :=
(
forall (p1: Z) (l1: (@list Constraint)) (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_prog (n) (l1)) X )) (PreH2 : (BP0 <> 0)) (PreH3 : (pr <> 0)) (PreH4 : (n >= 1)) (PreH5 : (n <= (INT_MAX - 1 ))) (PreH6 : (BP0_upper = 0)) (PreH7 : (BP0_lower = 0)) (PreH8 : (BP0_remain = 0)),
  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )
|--
  “ ((@equiv (@ MonadErr.M  unit (Z * (@list Constraint))) _) (lia_deduction_prog (n) (l1)) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (Z * (@list Constraint))) ((real_shadow_prog (n) (l1))) (lia_deduction_after_real_shadow)) ) ”
) \/
(
forall (p1: Z) (l1: (@list Constraint)) (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_prog (n) (l1)) X )) (PreH4 : (BP0 <> 0)) (PreH5 : (pr <> 0)) (PreH6 : (n >= 1)) (PreH7 : (n <= (INT_MAX - 1 ))) (PreH8 : (BP0_upper = 0)) (PreH9 : (BP0_lower = 0)) (PreH10 : (BP0_remain = 0)),
  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )
|--
  “ ((@equiv (@ MonadErr.M  unit (Z * (@list Constraint))) _) (lia_deduction_prog (n) (l1)) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (Z * (@list Constraint))) ((real_shadow_prog (n) (l1))) (lia_deduction_after_real_shadow)) ) ”
).

Definition lia_deduction_partial_solve_wit_1_pure_split_goal_1 :=
forall (p1: Z) (l1: (@list Constraint)) (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_prog (n) (l1)) X )) (PreH4 : (BP0 <> 0)) (PreH5 : (pr <> 0)) (PreH6 : (n >= 1)) (PreH7 : (n <= (INT_MAX - 1 ))) (PreH8 : (BP0_upper = 0)) (PreH9 : (BP0_lower = 0)) (PreH10 : (BP0_remain = 0)),
  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "pr" ) )) # Ptr  |-> pr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )
|--
  “ ((@equiv (@ MonadErr.M  unit (Z * (@list Constraint))) _) (lia_deduction_prog (n) (l1)) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (Z * (@list Constraint))) ((real_shadow_prog (n) (l1))) (lia_deduction_after_real_shadow)) ) ”
.

Definition lia_deduction_partial_solve_wit_1_aux :=
forall (p1: Z) (l1: (@list Constraint)) (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (BP0_upper: Z) (BP0_lower: Z) (BP0_remain: Z)  (PreH1 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_prog (n) (l1)) X )) (PreH2 : (BP0 <> 0)) (PreH3 : (pr <> 0)) (PreH4 : (n >= 1)) (PreH5 : (n <= (INT_MAX - 1 ))) (PreH6 : (BP0_upper = 0)) (PreH7 : (BP0_lower = 0)) (PreH8 : (BP0_remain = 0)),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )
|--
  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) (Z * (@list Constraint))) ((real_shadow_prog (n) (l1))) (lia_deduction_after_real_shadow)) X ) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> 0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> 0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> 0)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )
.

Definition lia_deduction_partial_solve_wit_1 := lia_deduction_partial_solve_wit_1_pure -> lia_deduction_partial_solve_wit_1_aux.

Definition lia_deduction_partial_solve_wit_2 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z)  (PreH1 : (p <> 0)) (PreH2 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH3 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH4 : (BP0 <> 0)) (PreH5 : (pr <> 0)) (PreH6 : (n >= 1)) (PreH7 : (n <= (INT_MAX - 1 ))),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList_seg p2 p (n + 1 ) l_done )
  **  (InequList p (n + 1 ) l_todo )
|--
  EX (x: Constraint)  (l0: (@list Constraint))  (y: Z)  (h: Z) ,
  “ (h <> 0) ”
  &&  “ (l_todo = ((@cons Constraint) (x) (l0))) ”
  &&  “ (p <> 0) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X ) ”
  &&  “ (l2 = ((@app Constraint) (l_done) (l_todo))) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (mpz_coef_array h (n + 1 ) x )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList_seg p2 p (n + 1 ) l_done )
.

Definition lia_deduction_partial_solve_wit_3 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l_done: (@list Constraint)) (l_todo: (@list Constraint)) (l2: (@list Constraint)) (p2: Z) (p: Z) (x: Constraint) (l0: (@list Constraint)) (y: Z) (h: Z)  (PreH1 : (h <> 0)) (PreH2 : (l_todo = ((@cons Constraint) (x) (l0)))) (PreH3 : (p <> 0)) (PreH4 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X )) (PreH5 : (l2 = ((@app Constraint) (l_done) (l_todo)))) (PreH6 : (BP0 <> 0)) (PreH7 : (pr <> 0)) (PreH8 : (n >= 1)) (PreH9 : (n <= (INT_MAX - 1 ))),
  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  (mpz_coef_array h (n + 1 ) x )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList_seg p2 p (n + 1 ) l_done )
|--
  “ (h <> 0) ”
  &&  “ (l_todo = ((@cons Constraint) (x) (l0))) ”
  &&  “ (p <> 0) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_scan_from_false (l2) (l_todo)) X ) ”
  &&  “ (l2 = ((@app Constraint) (l_done) (l_todo))) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  (store_Z h (coef_Znth (0) (x) (0)) )
  **  (mpz_coef_array_missing_i_rec h 0 0 (n + 1 ) x )
  **  ((&((p)  # "InequList" ->ₛ "coef")) # Ptr  |-> h)
  **  (InequList y (n + 1 ) l0 )
  **  ((&((p)  # "InequList" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList_seg p2 p (n + 1 ) l_done )
.

Definition lia_deduction_partial_solve_wit_4 :=
forall (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) (l2: (@list Constraint)) (p2: Z) (p: Z)  (PreH1 : ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2)))) X )) (PreH2 : (p <> 0)) (PreH3 : (BP0 <> 0)) (PreH4 : (pr <> 0)) (PreH5 : (n >= 1)) (PreH6 : (n <= (INT_MAX - 1 ))),
  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList p2 (n + 1 ) l2 )
|--
  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2)))) X ) ”
  &&  “ (p <> 0) ”
  &&  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  (InequList p2 (n + 1 ) l2 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
.

(* Shallow FunAssertion specs for lia_deduction. *)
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (retval = 1) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (0) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))))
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (retval = 1) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * (@list Constraint)) (@ MonadErr.M  unit B)) (c) ((makepair (1) (l2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * (@list Constraint)) (@ MonadErr.M  unit B)) (c) ((makepair (0) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))))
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) retval =>
(orp
  (EX (p2: Z)  (BP0_2: Z) ,
  “ (retval = 1) ”
  &&  “ (UNSAT l1 ) ”
  &&  ((pr) # Ptr  |-> p2)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2: (@list Constraint))  (BP0_3: Z) ,
  “ (retval = 0) ”
  &&  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_3)
  **  ((&((BP0_3)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_3)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_3)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))))
  F.

Definition lia_deduction_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (p1: Z) (l1: (@list Constraint)) (c: ((Z * (@list Constraint)) -> (@ MonadErr.M  unit B))) (X: (B -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) ,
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 ))
|--
EX (p1_2: Z) (l1_2: (@list Constraint)) (X_2: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0_2: Z) ,
  (EX (BP0_upper_2: Z)  (BP0_lower_2: Z)  (BP0_remain_2: Z) ,
  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_prog (n) (l1_2)) X_2 ) ”
  &&  “ (BP0_2 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper_2 = 0) ”
  &&  “ (BP0_lower_2 = 0) ”
  &&  “ (BP0_remain_2 = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain_2)
  **  ((pr) # Ptr  |-> p1_2)
  **  (InequList p1_2 (n + 1 ) l1_2 ))
  **
  (ALL (retval: Z),
(orp
  (EX (p2_3: Z)  (l2_3: (@list Constraint)) ,
  “ (retval = 1) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2_3)))) X_2 ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((pr) # Ptr  |-> p2_3)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_4: Z)  (l2_4: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (0) (l2_4)))) X_2 ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((pr) # Ptr  |-> p2_4)
  **  (InequList p2_4 (n + 1 ) l2_4 )
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)))
  -*
(orp
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (retval = 1) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * (@list Constraint)) (@ MonadErr.M  unit B)) (c) ((makepair (1) (l2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * (@list Constraint)) (@ MonadErr.M  unit B)) (c) ((makepair (0) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))))
.

Definition lia_deduction_low_level_spec_entail_high_level_spec :=
forall (p1: Z) (l1: (@list Constraint)) (BP0: Z) (pr: Z) (n: Z) ,
  (EX (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ (BP0 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper = 0) ”
  &&  “ (BP0_lower = 0) ”
  &&  “ (BP0_remain = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 ))
|--
EX (p1_2: Z) (l1_2: (@list Constraint)) (X: ((Z * (@list Constraint)) -> (unit -> Prop))) (BP0_2: Z) ,
  (EX (BP0_upper_2: Z)  (BP0_lower_2: Z)  (BP0_remain_2: Z) ,
  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) (lia_deduction_prog (n) (l1_2)) X ) ”
  &&  “ (BP0_2 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper_2 = 0) ”
  &&  “ (BP0_lower_2 = 0) ”
  &&  “ (BP0_remain_2 = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain_2)
  **  ((pr) # Ptr  |-> p1_2)
  **  (InequList p1_2 (n + 1 ) l1_2 ))
  **
  (ALL (retval: Z),
(orp
  (EX (p2_3: Z)  (l2_2: (@list Constraint)) ,
  “ (retval = 1) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (1) (l2_2)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((pr) # Ptr  |-> p2_3)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_4: Z)  (l2_3: (@list Constraint)) ,
  “ (retval = 0) ”
  &&  “ ((@safeExec unit (Z * (@list Constraint))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * (@list Constraint))) ((makepair (0) (l2_3)))) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((pr) # Ptr  |-> p2_4)
  **  (InequList p2_4 (n + 1 ) l2_3 )
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)))
  -*
(orp
  (EX (p2: Z)  (BP0_3: Z) ,
  “ (retval = 1) ”
  &&  “ (UNSAT l1 ) ”
  &&  ((pr) # Ptr  |-> p2)
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_3)
  **  ((&((BP0_3)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_3)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_3)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  (EX (p2_2: Z)  (l2: (@list Constraint))  (BP0_4: Z) ,
  “ (retval = 0) ”
  &&  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2 )
  **  ((( &( "BP0" ) )) # Ptr  |-> BP0_4)
  **  ((&((BP0_4)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_4)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_4)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))))
.

(* Shallow FunAssertion specs for real_shadow. *)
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)))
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit B)) (c) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)))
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 )))
  (fun '((_ as pr), (_ as n)) (_ : unit) =>
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)))
  F.

Definition real_shadow_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (p1: Z) (l1: (@list Constraint)) (c: ((@list Constraint) -> (@ MonadErr.M  unit B))) (X: (B -> (unit -> Prop))) (BP0: Z) (pr: Z) (n: Z) ,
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 ))
|--
EX (p1_2: Z) (l1_2: (@list Constraint)) (X_2: ((@list Constraint) -> (unit -> Prop))) (BP0_2: Z) ,
  (EX (BP0_upper_2: Z)  (BP0_lower_2: Z)  (BP0_remain_2: Z) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_prog (n) (l1_2)) X_2 ) ”
  &&  “ (BP0_2 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper_2 = 0) ”
  &&  “ (BP0_lower_2 = 0) ”
  &&  “ (BP0_remain_2 = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain_2)
  **  ((pr) # Ptr  |-> p1_2)
  **  (InequList p1_2 (n + 1 ) l1_2 ))
  **
  (  (EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l2_2)) X_2 ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  -*
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit B)) (c) (l2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)))
.

Definition real_shadow_low_level_spec_entail_high_level_spec :=
forall (p1: Z) (l1: (@list Constraint)) (BP0: Z) (pr: Z) (n: Z) ,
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  ((pr) # Ptr  |-> p1)
  **  (InequList p1 (n + 1 ) l1 ))
|--
EX (p1_2: Z) (l1_2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) (BP0_2: Z) ,
  (EX (BP0_upper_2: Z)  (BP0_lower_2: Z)  (BP0_remain_2: Z) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) (real_shadow_prog (n) (l1_2)) X ) ”
  &&  “ (BP0_2 <> 0) ”
  &&  “ (pr <> 0) ”
  &&  “ (n >= 1) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (n <= (INT_MAX - 1 )) ”
  &&  “ (BP0_upper_2 = 0) ”
  &&  “ (BP0_lower_2 = 0) ”
  &&  “ (BP0_remain_2 = 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain_2)
  **  ((pr) # Ptr  |-> p1_2)
  **  (InequList p1_2 (n + 1 ) l1_2 ))
  **
  (  (EX (p2_2: Z)  (l2_2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l2_2)) X ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((pr) # Ptr  |-> p2_2)
  **  (InequList p2_2 (n + 1 ) l2_2 )
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_))
  -*
  (EX (p2: Z)  (l2: (@list Constraint)) ,
  “ (LP_implies l1 l2 ) ”
  &&  “ (InequList_Zeros l2 1 (n + 1 ) ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((pr) # Ptr  |-> p2)
  **  (InequList p2 (n + 1 ) l2 )
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)))
.

(* Shallow FunAssertion specs for generate_new_constraint_list. *)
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

Definition generate_new_constraint_list_low_level_spec_entail_low_level_spec_aux_with_rel :=
forall (B: Type) (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (l_init: (@list Constraint)) (c: ((@list Constraint) -> (@ MonadErr.M  unit B))) (X: (B -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (init: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Constraint) B) ((generate_new_constraint_list_prog (cur_num) (l1) (l2) (l_init))) (c)) X ) ”
  &&  “ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (InequList_nth_pos cur_num l1 ) ”
  &&  “ (InequList_nth_neg cur_num l2 ) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList init n l_init ))
|--
EX (n_2: Z) (l1_2: (@list Constraint)) (l2_2: (@list Constraint)) (l_init_2: (@list Constraint)) (X_2: ((@list Constraint) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (@list Constraint)) (@ATrue unit) (generate_new_constraint_list_prog (cur_num) (l1_2) (l2_2) (l_init_2)) X_2 ) ”
  &&  “ (n_2 = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n_2) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (InequList r1 n_2 l1_2 )
  **  (InequList r2 n_2 l2_2 )
  **  (InequList init n_2 l_init_2 ))
  **
  (ALL (retval: Z),
  (EX (l3_2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l3_2)) X_2 ) ”
  &&  (InequList r1 n_2 l1_2 )
  **  (InequList r2 n_2 l2_2 )
  **  (InequList retval n_2 l3_2 ))
  -*
  (EX (l3: (@list Constraint))  (l4: (@list Constraint)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (@list Constraint) (@ MonadErr.M  unit B)) (c) (l3)) X ) ”
  &&  “ (generate_new_constraints cur_num l1 l2 l4 ) ”
  &&  “ (l3 = ((@app Constraint) (l4) (l_init))) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList retval n l3 )))
.

Definition generate_new_constraint_list_low_level_spec_entail_high_level_spec :=
forall (n: Z) (l1: (@list Constraint)) (l2: (@list Constraint)) (l_init: (@list Constraint)) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) (init: Z) ,
  (“ (n = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (InequList_nth_pos cur_num l1 ) ”
  &&  “ (InequList_nth_neg cur_num l2 ) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList init n l_init ))
|--
EX (n_2: Z) (l1_2: (@list Constraint)) (l2_2: (@list Constraint)) (l_init_2: (@list Constraint)) (X: ((@list Constraint) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (@list Constraint)) (@ATrue unit) (generate_new_constraint_list_prog (cur_num) (l1_2) (l2_2) (l_init_2)) X ) ”
  &&  “ (n_2 = (num + 1 )) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < n_2) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  (InequList r1 n_2 l1_2 )
  **  (InequList r2 n_2 l2_2 )
  **  (InequList init n_2 l_init_2 ))
  **
  (ALL (retval: Z),
  (EX (l3_2: (@list Constraint)) ,
  “ ((@safeExec unit (@list Constraint)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Constraint)) (l3_2)) X ) ”
  &&  (InequList r1 n_2 l1_2 )
  **  (InequList r2 n_2 l2_2 )
  **  (InequList retval n_2 l3_2 ))
  -*
  (EX (l3: (@list Constraint))  (l4: (@list Constraint)) ,
  “ (generate_new_constraints cur_num l1 l2 l4 ) ”
  &&  “ (l3 = ((@app Constraint) (l4) (l_init))) ”
  &&  (InequList r1 n l1 )
  **  (InequList r2 n l2 )
  **  (InequList retval n l3 )))
.

(* Shallow FunAssertion specs for generate_new_constr. *)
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

Definition generate_new_constr_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (c1: Constraint) (c2: Constraint) (c: (Constraint -> (@ MonadErr.M  unit B))) (X: (B -> (unit -> Prop))) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Constraint B) ((generate_new_constr_prog (cur_num) (c1) (c2))) (c)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 ))
|--
EX (c1_2: Constraint) (c2_2: Constraint) (X_2: (Constraint -> (unit -> Prop))) ,
  (“ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1_2) (c2_2)) X_2 ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1_2 )
  **  (mpz_coef_array r2 (num + 1 ) c2_2 ))
  **
  (ALL (retval: Z),
  (EX (c3_2: Constraint) ,
  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Constraint) (c3_2)) X_2 ) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1_2 )
  **  (mpz_coef_array r2 (num + 1 ) c2_2 )
  **  (mpz_coef_array retval (num + 1 ) c3_2 ))
  -*
  (EX (c3: Constraint) ,
  “ (retval <> 0) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@applyf Constraint (@ MonadErr.M  unit B)) (c) (c3)) X ) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array retval (num + 1 ) c3 )))
.

Definition generate_new_constr_low_level_spec_entail_high_level_spec :=
forall (c1: Constraint) (c2: Constraint) (r1: Z) (r2: Z) (num: Z) (cur_num: Z) ,
  (“ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  “ ((coef_Znth (cur_num) (c1) (0)) > 0) ”
  &&  “ ((coef_Znth (cur_num) (c2) (0)) < 0) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 ))
|--
EX (c1_2: Constraint) (c2_2: Constraint) (X: (Constraint -> (unit -> Prop))) ,
  (“ ((@safeExec unit Constraint) (@ATrue unit) (generate_new_constr_prog (cur_num) (c1_2) (c2_2)) X ) ”
  &&  “ (1 <= cur_num) ”
  &&  “ (cur_num < (num + 1 )) ”
  &&  “ (num <= (INT_MAX - 1 )) ”
  &&  “ (r1 <> 0) ”
  &&  “ (r2 <> 0) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1_2 )
  **  (mpz_coef_array r2 (num + 1 ) c2_2 ))
  **
  (ALL (retval: Z),
  (EX (c3_2: Constraint) ,
  “ (retval <> 0) ”
  &&  “ ((@safeExec unit Constraint) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Constraint) (c3_2)) X ) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1_2 )
  **  (mpz_coef_array r2 (num + 1 ) c2_2 )
  **  (mpz_coef_array retval (num + 1 ) c3_2 ))
  -*
  (EX (c3: Constraint) ,
  “ (retval <> 0) ”
  &&  “ (generate_new_constraint cur_num c1 c2 c3 ) ”
  &&  (mpz_coef_array r1 (num + 1 ) c1 )
  **  (mpz_coef_array r2 (num + 1 ) c2 )
  **  (mpz_coef_array retval (num + 1 ) c3 )))
.

(* Shallow FunAssertion specs for eliminate. *)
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit BP) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ BP) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit B)) (c) (b)) X ) ”
  &&  “ (eliminate_xn num l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit B)) (c) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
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
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l )))
  (fun '((_ as r), (_ as num)) (_ : unit) =>
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ (eliminate_xn num l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (InequList_nth_pos num up ) ”
  &&  “ (InequList_nth_neg num lo ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
  F.

Definition eliminate_low_level_spec_entail_low_level_spec_aux_with_rel :=
forall (B: Type) (n: Z) (l: (@list Constraint)) (c: (BP -> (@ MonadErr.M  unit B))) (X: (B -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ BP B) ((eliminate_prog (num) (l))) (c)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l ))
|--
EX (n_2: Z) (l_2: (@list Constraint)) (X_2: (BP -> (unit -> Prop))) (BP0_2: Z) ,
  (“ ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l_2)) X_2 ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n_2) ”
  &&  “ (BP0_2 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n_2 l_2 ))
  **
  (  (EX (b_2: BP)  (up_2: (@list Constraint))  (lo_2: (@list Constraint))  (re_2: (@list Constraint))  (BP0_upper_2: Z)  (BP0_lower_2: Z)  (BP0_remain_2: Z) ,
  “ ((@safeExec unit BP) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ BP) (b_2)) X_2 ) ”
  &&  “ (form_BP up_2 lo_2 re_2 b_2 ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper_2)
  **  (InequList BP0_upper_2 n_2 up_2 )
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower_2)
  **  (InequList BP0_lower_2 n_2 lo_2 )
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain_2)
  **  (InequList BP0_remain_2 n_2 re_2 ))
  -*
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit B)) (c) (b)) X ) ”
  &&  “ (eliminate_xn num l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
.

Definition eliminate_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (n: Z) (l: (@list Constraint)) (c: (BP -> (@ MonadErr.M  unit B))) (X: (B -> (unit -> Prop))) (BP0: Z) (r: Z) (num: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ BP B) ((eliminate_prog (num) (l))) (c)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l ))
|--
EX (n_2: Z) (l_2: (@list Constraint)) (X_2: (BP -> (unit -> Prop))) (BP0_2: Z) ,
  (“ ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l_2)) X_2 ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n_2) ”
  &&  “ (BP0_2 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n_2 l_2 ))
  **
  (  (EX (b_2: BP)  (up_2: (@list Constraint))  (lo_2: (@list Constraint))  (re_2: (@list Constraint))  (BP0_upper_2: Z)  (BP0_lower_2: Z)  (BP0_remain_2: Z) ,
  “ ((@safeExec unit BP) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ BP) (b_2)) X_2 ) ”
  &&  “ (form_BP up_2 lo_2 re_2 b_2 ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper_2)
  **  (InequList BP0_upper_2 n_2 up_2 )
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower_2)
  **  (InequList BP0_lower_2 n_2 lo_2 )
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain_2)
  **  (InequList BP0_remain_2 n_2 re_2 ))
  -*
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf BP (@ MonadErr.M  unit B)) (c) (b)) X ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
.

Definition eliminate_low_level_spec_entail_high_level_spec :=
forall (n: Z) (l: (@list Constraint)) (BP0: Z) (r: Z) (num: Z) ,
  (“ (1 <= num) ”
  &&  “ (num < n) ”
  &&  “ (BP0 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n l ))
|--
EX (n_2: Z) (l_2: (@list Constraint)) (X: (BP -> (unit -> Prop))) (BP0_2: Z) ,
  (“ ((@safeExec unit BP) (@ATrue unit) (eliminate_prog (num) (l_2)) X ) ”
  &&  “ (1 <= num) ”
  &&  “ (num < n_2) ”
  &&  “ (BP0_2 <> 0) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |->_)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |->_)
  **  (InequList r n_2 l_2 ))
  **
  (  (EX (b_2: BP)  (up_2: (@list Constraint))  (lo_2: (@list Constraint))  (re_2: (@list Constraint))  (BP0_upper_2: Z)  (BP0_lower_2: Z)  (BP0_remain_2: Z) ,
  “ ((@safeExec unit BP) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ BP) (b_2)) X ) ”
  &&  “ (form_BP up_2 lo_2 re_2 b_2 ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0_2)
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper_2)
  **  (InequList BP0_upper_2 n_2 up_2 )
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower_2)
  **  (InequList BP0_lower_2 n_2 lo_2 )
  **  ((&((BP0_2)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain_2)
  **  (InequList BP0_remain_2 n_2 re_2 ))
  -*
  (EX (b: BP)  (up: (@list Constraint))  (lo: (@list Constraint))  (re: (@list Constraint))  (BP0_upper: Z)  (BP0_lower: Z)  (BP0_remain: Z) ,
  “ (eliminate_xn num l b ) ”
  &&  “ (form_BP up lo re b ) ”
  &&  “ (InequList_nth_pos num up ) ”
  &&  “ (InequList_nth_neg num lo ) ”
  &&  ((( &( "BP0" ) )) # Ptr  |-> BP0)
  **  ((&((BP0)  # "BoundPair" ->ₛ "upper")) # Ptr  |-> BP0_upper)
  **  (InequList BP0_upper n up )
  **  ((&((BP0)  # "BoundPair" ->ₛ "lower")) # Ptr  |-> BP0_lower)
  **  (InequList BP0_lower n lo )
  **  ((&((BP0)  # "BoundPair" ->ₛ "remain")) # Ptr  |-> BP0_remain)
  **  (InequList BP0_remain n re )))
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include fme_gmp_Strategy_Correct.
Include safeexec_fme_gmp_Strategy_Correct.

Axiom proof_of_NilInequList_safety_wit_1 : NilInequList_safety_wit_1.
Axiom proof_of_NilInequList_return_wit_1 : NilInequList_return_wit_1.
Axiom proof_of_ConsInequList_return_wit_1 : ConsInequList_return_wit_1.
Axiom proof_of_ConsInequList_partial_solve_wit_1 : ConsInequList_partial_solve_wit_1.
Axiom proof_of_free_InequList_safety_wit_1 : free_InequList_safety_wit_1.
Axiom proof_of_free_InequList_safety_wit_2 : free_InequList_safety_wit_2.
Axiom proof_of_free_InequList_safety_wit_3 : free_InequList_safety_wit_3.
Axiom proof_of_free_InequList_safety_wit_4 : free_InequList_safety_wit_4.
Axiom proof_of_free_InequList_return_wit_1 : free_InequList_return_wit_1.
Axiom proof_of_free_InequList_return_wit_2 : free_InequList_return_wit_2.
Axiom proof_of_free_InequList_return_wit_3 : free_InequList_return_wit_3.
Axiom proof_of_free_InequList_partial_solve_wit_1 : free_InequList_partial_solve_wit_1.
Axiom proof_of_free_InequList_partial_solve_wit_2 : free_InequList_partial_solve_wit_2.
Axiom proof_of_free_InequList_partial_solve_wit_3 : free_InequList_partial_solve_wit_3.
Axiom proof_of_free_InequList_partial_solve_wit_4 : free_InequList_partial_solve_wit_4.
Axiom proof_of_free_InequList_partial_solve_wit_5 : free_InequList_partial_solve_wit_5.
Axiom proof_of_eliminate_safety_wit_1 : eliminate_safety_wit_1.
Axiom proof_of_eliminate_safety_wit_2 : eliminate_safety_wit_2.
Axiom proof_of_eliminate_safety_wit_3 : eliminate_safety_wit_3.
Axiom proof_of_eliminate_safety_wit_4 : eliminate_safety_wit_4.
Axiom proof_of_eliminate_safety_wit_5 : eliminate_safety_wit_5.
Axiom proof_of_eliminate_safety_wit_6 : eliminate_safety_wit_6.
Axiom proof_of_eliminate_safety_wit_7 : eliminate_safety_wit_7.
Axiom proof_of_eliminate_safety_wit_8 : eliminate_safety_wit_8.
Axiom proof_of_eliminate_safety_wit_9 : eliminate_safety_wit_9.
Axiom proof_of_eliminate_safety_wit_10 : eliminate_safety_wit_10.
Axiom proof_of_eliminate_safety_wit_11 : eliminate_safety_wit_11.
Axiom proof_of_eliminate_entail_wit_1 : eliminate_entail_wit_1.
Axiom proof_of_eliminate_entail_wit_2_1 : eliminate_entail_wit_2_1.
Axiom proof_of_eliminate_entail_wit_2_2 : eliminate_entail_wit_2_2.
Axiom proof_of_eliminate_entail_wit_2_3 : eliminate_entail_wit_2_3.
Axiom proof_of_eliminate_return_wit_1 : eliminate_return_wit_1.
Axiom proof_of_eliminate_partial_solve_wit_1 : eliminate_partial_solve_wit_1.
Axiom proof_of_eliminate_partial_solve_wit_2 : eliminate_partial_solve_wit_2.
Axiom proof_of_eliminate_partial_solve_wit_3 : eliminate_partial_solve_wit_3.
Axiom proof_of_eliminate_partial_solve_wit_4 : eliminate_partial_solve_wit_4.
Axiom proof_of_eliminate_partial_solve_wit_5 : eliminate_partial_solve_wit_5.
Axiom proof_of_generate_new_constr_safety_wit_1 : generate_new_constr_safety_wit_1.
Axiom proof_of_generate_new_constr_safety_wit_2 : generate_new_constr_safety_wit_2.
Axiom proof_of_generate_new_constr_safety_wit_3 : generate_new_constr_safety_wit_3.
Axiom proof_of_generate_new_constr_safety_wit_4 : generate_new_constr_safety_wit_4.
Axiom proof_of_generate_new_constr_safety_wit_5 : generate_new_constr_safety_wit_5.
Axiom proof_of_generate_new_constr_entail_wit_1 : generate_new_constr_entail_wit_1.
Axiom proof_of_generate_new_constr_entail_wit_2 : generate_new_constr_entail_wit_2.
Axiom proof_of_generate_new_constr_return_wit_1 : generate_new_constr_return_wit_1.
Axiom proof_of_generate_new_constr_partial_solve_wit_1 : generate_new_constr_partial_solve_wit_1.
Axiom proof_of_generate_new_constr_partial_solve_wit_2 : generate_new_constr_partial_solve_wit_2.
Axiom proof_of_generate_new_constr_partial_solve_wit_3 : generate_new_constr_partial_solve_wit_3.
Axiom proof_of_generate_new_constr_partial_solve_wit_4 : generate_new_constr_partial_solve_wit_4.
Axiom proof_of_generate_new_constr_partial_solve_wit_5 : generate_new_constr_partial_solve_wit_5.
Axiom proof_of_generate_new_constr_partial_solve_wit_6 : generate_new_constr_partial_solve_wit_6.
Axiom proof_of_generate_new_constr_partial_solve_wit_7 : generate_new_constr_partial_solve_wit_7.
Axiom proof_of_generate_new_constr_partial_solve_wit_8 : generate_new_constr_partial_solve_wit_8.
Axiom proof_of_generate_new_constr_partial_solve_wit_9 : generate_new_constr_partial_solve_wit_9.
Axiom proof_of_generate_new_constr_partial_solve_wit_10 : generate_new_constr_partial_solve_wit_10.
Axiom proof_of_generate_new_constr_partial_solve_wit_11 : generate_new_constr_partial_solve_wit_11.
Axiom proof_of_generate_new_constr_partial_solve_wit_12 : generate_new_constr_partial_solve_wit_12.
Axiom proof_of_generate_new_constr_partial_solve_wit_13 : generate_new_constr_partial_solve_wit_13.
Axiom proof_of_generate_new_constr_partial_solve_wit_14 : generate_new_constr_partial_solve_wit_14.
Axiom proof_of_generate_new_constr_partial_solve_wit_15 : generate_new_constr_partial_solve_wit_15.
Axiom proof_of_generate_new_constr_partial_solve_wit_16_pure : generate_new_constr_partial_solve_wit_16_pure.
Axiom proof_of_generate_new_constr_partial_solve_wit_16 : generate_new_constr_partial_solve_wit_16.
Axiom proof_of_generate_new_constr_partial_solve_wit_17_pure : generate_new_constr_partial_solve_wit_17_pure.
Axiom proof_of_generate_new_constr_partial_solve_wit_17 : generate_new_constr_partial_solve_wit_17.
Axiom proof_of_generate_new_constr_partial_solve_wit_18 : generate_new_constr_partial_solve_wit_18.
Axiom proof_of_generate_new_constr_partial_solve_wit_19 : generate_new_constr_partial_solve_wit_19.
Axiom proof_of_generate_new_constr_partial_solve_wit_20 : generate_new_constr_partial_solve_wit_20.
Axiom proof_of_generate_new_constr_partial_solve_wit_21 : generate_new_constr_partial_solve_wit_21.
Axiom proof_of_generate_new_constr_partial_solve_wit_22 : generate_new_constr_partial_solve_wit_22.
Axiom proof_of_generate_new_constr_partial_solve_wit_23 : generate_new_constr_partial_solve_wit_23.
Axiom proof_of_generate_new_constr_partial_solve_wit_24 : generate_new_constr_partial_solve_wit_24.
Axiom proof_of_generate_new_constr_partial_solve_wit_25 : generate_new_constr_partial_solve_wit_25.
Axiom proof_of_generate_new_constr_partial_solve_wit_26 : generate_new_constr_partial_solve_wit_26.
Axiom proof_of_generate_new_constr_partial_solve_wit_27 : generate_new_constr_partial_solve_wit_27.
Axiom proof_of_generate_new_constr_partial_solve_wit_28 : generate_new_constr_partial_solve_wit_28.
Axiom proof_of_generate_new_constr_partial_solve_wit_29 : generate_new_constr_partial_solve_wit_29.
Axiom proof_of_generate_new_constr_partial_solve_wit_30 : generate_new_constr_partial_solve_wit_30.
Axiom proof_of_generate_new_constr_partial_solve_wit_31 : generate_new_constr_partial_solve_wit_31.
Axiom proof_of_generate_new_constr_partial_solve_wit_32 : generate_new_constr_partial_solve_wit_32.
Axiom proof_of_generate_new_constr_partial_solve_wit_33 : generate_new_constr_partial_solve_wit_33.
Axiom proof_of_generate_new_constraint_list_safety_wit_1 : generate_new_constraint_list_safety_wit_1.
Axiom proof_of_generate_new_constraint_list_safety_wit_2 : generate_new_constraint_list_safety_wit_2.
Axiom proof_of_generate_new_constraint_list_entail_wit_1 : generate_new_constraint_list_entail_wit_1.
Axiom proof_of_generate_new_constraint_list_entail_wit_2 : generate_new_constraint_list_entail_wit_2.
Axiom proof_of_generate_new_constraint_list_entail_wit_3 : generate_new_constraint_list_entail_wit_3.
Axiom proof_of_generate_new_constraint_list_entail_wit_4 : generate_new_constraint_list_entail_wit_4.
Axiom proof_of_generate_new_constraint_list_entail_wit_5 : generate_new_constraint_list_entail_wit_5.
Axiom proof_of_generate_new_constraint_list_return_wit_1 : generate_new_constraint_list_return_wit_1.
Axiom proof_of_generate_new_constraint_list_partial_solve_wit_1_pure : generate_new_constraint_list_partial_solve_wit_1_pure.
Axiom proof_of_generate_new_constraint_list_partial_solve_wit_1 : generate_new_constraint_list_partial_solve_wit_1.
Axiom proof_of_generate_new_constraint_list_partial_solve_wit_2 : generate_new_constraint_list_partial_solve_wit_2.
Axiom proof_of_generate_new_constraint_list_partial_solve_wit_3 : generate_new_constraint_list_partial_solve_wit_3.
Axiom proof_of_real_shadow_safety_wit_1 : real_shadow_safety_wit_1.
Axiom proof_of_real_shadow_safety_wit_2 : real_shadow_safety_wit_2.
Axiom proof_of_real_shadow_safety_wit_3 : real_shadow_safety_wit_3.
Axiom proof_of_real_shadow_safety_wit_4 : real_shadow_safety_wit_4.
Axiom proof_of_real_shadow_safety_wit_5 : real_shadow_safety_wit_5.
Axiom proof_of_real_shadow_safety_wit_6 : real_shadow_safety_wit_6.
Axiom proof_of_real_shadow_safety_wit_7 : real_shadow_safety_wit_7.
Axiom proof_of_real_shadow_safety_wit_8 : real_shadow_safety_wit_8.
Axiom proof_of_real_shadow_safety_wit_9 : real_shadow_safety_wit_9.
Axiom proof_of_real_shadow_safety_wit_10 : real_shadow_safety_wit_10.
Axiom proof_of_real_shadow_safety_wit_11 : real_shadow_safety_wit_11.
Axiom proof_of_real_shadow_safety_wit_12 : real_shadow_safety_wit_12.
Axiom proof_of_real_shadow_safety_wit_13 : real_shadow_safety_wit_13.
Axiom proof_of_real_shadow_safety_wit_14 : real_shadow_safety_wit_14.
Axiom proof_of_real_shadow_entail_wit_1 : real_shadow_entail_wit_1.
Axiom proof_of_real_shadow_entail_wit_2_1 : real_shadow_entail_wit_2_1.
Axiom proof_of_real_shadow_entail_wit_2_2 : real_shadow_entail_wit_2_2.
Axiom proof_of_real_shadow_return_wit_1 : real_shadow_return_wit_1.
Axiom proof_of_real_shadow_return_wit_2 : real_shadow_return_wit_2.
Axiom proof_of_real_shadow_return_wit_3 : real_shadow_return_wit_3.
Axiom proof_of_real_shadow_partial_solve_wit_1_pure : real_shadow_partial_solve_wit_1_pure.
Axiom proof_of_real_shadow_partial_solve_wit_1 : real_shadow_partial_solve_wit_1.
Axiom proof_of_real_shadow_partial_solve_wit_2 : real_shadow_partial_solve_wit_2.
Axiom proof_of_real_shadow_partial_solve_wit_3 : real_shadow_partial_solve_wit_3.
Axiom proof_of_real_shadow_partial_solve_wit_4_pure : real_shadow_partial_solve_wit_4_pure.
Axiom proof_of_real_shadow_partial_solve_wit_4 : real_shadow_partial_solve_wit_4.
Axiom proof_of_real_shadow_partial_solve_wit_5_pure : real_shadow_partial_solve_wit_5_pure.
Axiom proof_of_real_shadow_partial_solve_wit_5 : real_shadow_partial_solve_wit_5.
Axiom proof_of_real_shadow_partial_solve_wit_6 : real_shadow_partial_solve_wit_6.
Axiom proof_of_real_shadow_partial_solve_wit_7 : real_shadow_partial_solve_wit_7.
Axiom proof_of_real_shadow_partial_solve_wit_8 : real_shadow_partial_solve_wit_8.
Axiom proof_of_real_shadow_partial_solve_wit_9 : real_shadow_partial_solve_wit_9.
Axiom proof_of_lia_deduction_safety_wit_1 : lia_deduction_safety_wit_1.
Axiom proof_of_lia_deduction_safety_wit_2 : lia_deduction_safety_wit_2.
Axiom proof_of_lia_deduction_safety_wit_3 : lia_deduction_safety_wit_3.
Axiom proof_of_lia_deduction_safety_wit_4 : lia_deduction_safety_wit_4.
Axiom proof_of_lia_deduction_safety_wit_5 : lia_deduction_safety_wit_5.
Axiom proof_of_lia_deduction_safety_wit_6 : lia_deduction_safety_wit_6.
Axiom proof_of_lia_deduction_safety_wit_7 : lia_deduction_safety_wit_7.
Axiom proof_of_lia_deduction_safety_wit_8 : lia_deduction_safety_wit_8.
Axiom proof_of_lia_deduction_safety_wit_9 : lia_deduction_safety_wit_9.
Axiom proof_of_lia_deduction_entail_wit_1 : lia_deduction_entail_wit_1.
Axiom proof_of_lia_deduction_entail_wit_2 : lia_deduction_entail_wit_2.
Axiom proof_of_lia_deduction_entail_wit_3_1 : lia_deduction_entail_wit_3_1.
Axiom proof_of_lia_deduction_entail_wit_3_2 : lia_deduction_entail_wit_3_2.
Axiom proof_of_lia_deduction_return_wit_1 : lia_deduction_return_wit_1.
Axiom proof_of_lia_deduction_return_wit_2 : lia_deduction_return_wit_2.
Axiom proof_of_lia_deduction_partial_solve_wit_1_pure : lia_deduction_partial_solve_wit_1_pure.
Axiom proof_of_lia_deduction_partial_solve_wit_1 : lia_deduction_partial_solve_wit_1.
Axiom proof_of_lia_deduction_partial_solve_wit_2 : lia_deduction_partial_solve_wit_2.
Axiom proof_of_lia_deduction_partial_solve_wit_3 : lia_deduction_partial_solve_wit_3.
Axiom proof_of_lia_deduction_partial_solve_wit_4 : lia_deduction_partial_solve_wit_4.
Axiom proof_of_lia_deduction_low_level_spec_entail_low_level_spec_aux : lia_deduction_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_lia_deduction_low_level_spec_entail_high_level_spec : lia_deduction_low_level_spec_entail_high_level_spec.
Axiom proof_of_real_shadow_low_level_spec_entail_low_level_spec_aux : real_shadow_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_real_shadow_low_level_spec_entail_high_level_spec : real_shadow_low_level_spec_entail_high_level_spec.
Axiom proof_of_generate_new_constraint_list_low_level_spec_entail_low_level_spec_aux_with_rel : generate_new_constraint_list_low_level_spec_entail_low_level_spec_aux_with_rel.
Axiom proof_of_generate_new_constraint_list_low_level_spec_entail_high_level_spec : generate_new_constraint_list_low_level_spec_entail_high_level_spec.
Axiom proof_of_generate_new_constr_low_level_spec_entail_low_level_spec_aux : generate_new_constr_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_generate_new_constr_low_level_spec_entail_high_level_spec : generate_new_constr_low_level_spec_entail_high_level_spec.
Axiom proof_of_eliminate_low_level_spec_entail_low_level_spec_aux_with_rel : eliminate_low_level_spec_entail_low_level_spec_aux_with_rel.
Axiom proof_of_eliminate_low_level_spec_entail_low_level_spec_aux : eliminate_low_level_spec_entail_low_level_spec_aux.
Axiom proof_of_eliminate_low_level_spec_entail_high_level_spec : eliminate_low_level_spec_entail_high_level_spec.

End VC_Correct.
