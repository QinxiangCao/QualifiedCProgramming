From Stdlib Require Import Reals.
Local Open Scope R_scope.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_tutorial Require Export float_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := float_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module double_ge_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double); (CT_basic CT_double)], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double); (CT_basic CT_double)], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_isFinite y ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
(orp
  (“ (fp64_ge x y ) ”
  &&  “ (retval = 1) ”
  &&  emp)
  (“ (fp64_lt x y ) ”
  &&  “ (retval = 0) ”
  &&  emp)))
  F.
End WithCEnv.
End double_ge_branch.
Module double_eq_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double); (CT_basic CT_double)], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double); (CT_basic CT_double)], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_isFinite y ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
(orp
  (“ (fp64_eq x y ) ”
  &&  “ (retval = 1) ”
  &&  emp)
  (“ (fp64_ne x y ) ”
  &&  “ (retval = 0) ”
  &&  emp)))
  F.
End WithCEnv.
End double_eq_branch.
Module float_ne_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float); (CT_basic CT_float)], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float); (CT_basic CT_float)], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite y ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
(orp
  (“ (fp32_ne x y ) ”
  &&  “ (retval = 1) ”
  &&  emp)
  (“ (fp32_eq x y ) ”
  &&  “ (retval = 0) ”
  &&  emp)))
  F.
End WithCEnv.
End float_ne_branch.
Module float_lt_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float); (CT_basic CT_float)], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float); (CT_basic CT_float)], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite y ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
(orp
  (“ (fp32_lt x y ) ”
  &&  “ (retval = 1) ”
  &&  emp)
  (“ (fp32_ge x y ) ”
  &&  “ (retval = 0) ”
  &&  emp)))
  F.
End WithCEnv.
End float_lt_branch.
Module float_neg_involution_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float)], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float)], i32)%ctype
  (fun x =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite (fp32_neg (x)) ) ”
  &&  “ (fp32_isFinite (fp32_neg ((fp32_neg (x)))) ) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = 1) ”
  &&  emp))
  F.
End WithCEnv.
End float_neg_involution_branch.
Module double_div_self_one_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double)], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double)], i32)%ctype
  (fun x =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_ne x (fp64_of_real ((0.0)%R)) ) ”
  &&  “ (fp64_isFinite (fp64_div (x) (x)) ) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = 1) ”
  &&  emp))
  F.
End WithCEnv.
End double_div_self_one_branch.
Module float_sub_self_zero_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float)], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float)], i32)%ctype
  (fun x =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite (fp32_sub (x) (x)) ) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = 1) ”
  &&  emp))
  F.
End WithCEnv.
End float_sub_self_zero_branch.
Module double_literal_div_exact.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([], (CT_basic CT_double))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp64_eq retval (fp64_of_real ((3.0)%R))) ”
  &&  emp))
  F.
End WithCEnv.
End double_literal_div_exact.
Module float_literal_mul_exact.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([], (CT_basic CT_float))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp32_eq retval (fp32_of_real ((3.0)%R))) ”
  &&  emp))
  F.
End WithCEnv.
End float_literal_mul_exact.
Module double_mul_add_chain.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double); (CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double); (CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_isFinite y ) ”
  &&  “ (fp64_isFinite z ) ”
  &&  “ (fp64_isFinite (fp64_mul (x) (y)) ) ”
  &&  “ (fp64_isFinite (fp64_add ((fp64_mul (x) (y))) (z)) ) ”
  &&  emp))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (“ (fp64_eq retval (fp64_add ((fp64_mul (x) (y))) (z))) ”
  &&  emp))
  F.
End WithCEnv.
End double_mul_add_chain.
Module float_add_sub_chain.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float); (CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite y ) ”
  &&  “ (fp32_isFinite z ) ”
  &&  “ (fp32_isFinite (fp32_add (x) (y)) ) ”
  &&  “ (fp32_isFinite (fp32_sub ((fp32_add (x) (y))) (z)) ) ”
  &&  emp))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (“ (fp32_eq retval (fp32_sub ((fp32_add (x) (y))) (z))) ”
  &&  emp))
  F.
End WithCEnv.
End float_add_sub_chain.
Module double_mixed_expression.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_isFinite y ) ”
  &&  “ (fp64_isFinite (fp64_add (x) (y)) ) ”
  &&  “ (fp64_isFinite (fp64_sub (x) (y)) ) ”
  &&  “ (fp64_isFinite (fp64_mul ((fp64_add (x) (y))) ((fp64_sub (x) (y)))) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp64_eq retval (fp64_mul ((fp64_add (x) (y))) ((fp64_sub (x) (y))))) ”
  &&  emp))
  F.
End WithCEnv.
End double_mixed_expression.
Module float_mixed_expression.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite y ) ”
  &&  “ (fp32_isFinite (fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y)))) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp32_eq retval (fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y))))) ”
  &&  emp))
  F.
End WithCEnv.
End float_mixed_expression.
Module double_div.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_isFinite y ) ”
  &&  “ (fp64_ne y (fp64_of_real ((0.0)%R)) ) ”
  &&  “ (fp64_isFinite (fp64_div (x) (y)) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp64_eq retval (fp64_div (x) (y))) ”
  &&  emp))
  F.
End WithCEnv.
End double_div.
Module float_div.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite y ) ”
  &&  “ (fp32_ne y (fp32_of_real ((0.0)%R)) ) ”
  &&  “ (fp32_isFinite (fp32_div (x) (y)) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp32_eq retval (fp32_div (x) (y))) ”
  &&  emp))
  F.
End WithCEnv.
End float_div.
Module double_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_isFinite y ) ”
  &&  “ (fp64_isFinite (fp64_mul (x) (y)) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp64_eq retval (fp64_mul (x) (y))) ”
  &&  emp))
  F.
End WithCEnv.
End double_mul.
Module float_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite y ) ”
  &&  “ (fp32_isFinite (fp32_mul (x) (y)) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp32_eq retval (fp32_mul (x) (y))) ”
  &&  emp))
  F.
End WithCEnv.
End float_mul.
Module double_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_isFinite y ) ”
  &&  “ (fp64_isFinite (fp64_sub (x) (y)) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp64_eq retval (fp64_sub (x) (y))) ”
  &&  emp))
  F.
End WithCEnv.
End double_sub.
Module float_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float); (CT_basic CT_float)], (CT_basic CT_float))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite y ) ”
  &&  “ (fp32_isFinite (fp32_sub (x) (y)) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp32_eq retval (fp32_sub (x) (y))) ”
  &&  emp))
  F.
End WithCEnv.
End float_sub.
Module double_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double)], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double)], (CT_basic CT_double))%ctype
  (fun x =>
  (“ (fp64_isFinite x ) ”
  &&  emp))
  (fun x retval =>
  (“ (fp64_eq retval (fp64_neg (x))) ”
  &&  emp))
  F.
End WithCEnv.
End double_neg.
Module float_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float)], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float)], (CT_basic CT_float))%ctype
  (fun x =>
  (“ (fp32_isFinite x ) ”
  &&  emp))
  (fun x retval =>
  (“ (fp32_eq retval (fp32_neg (x))) ”
  &&  emp))
  F.
End WithCEnv.
End float_neg.
Module double_literal_arithmetic.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([], (CT_basic CT_double))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp64_eq retval (fp64_div ((fp64_mul ((fp64_add ((fp64_of_real ((1.0)%R))) ((fp64_of_real ((2.0)%R))))) ((fp64_sub ((fp64_of_real ((3.0)%R))) ((fp64_of_real ((4.0)%R))))))) ((fp64_of_real ((5.0)%R))))) ”
  &&  emp))
  F.
End WithCEnv.
End double_literal_arithmetic.
Module float_literal_arithmetic.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([], (CT_basic CT_float))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp32_eq retval (fp32_div ((fp32_mul ((fp32_add ((fp32_of_real ((1.0)%R))) ((fp32_of_real ((2.0)%R))))) ((fp32_sub ((fp32_of_real ((3.0)%R))) ((fp32_of_real ((4.0)%R))))))) ((fp32_of_real ((5.0)%R))))) ”
  &&  emp))
  F.
End WithCEnv.
End float_literal_arithmetic.
Module double_add_literal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double)], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double)], (CT_basic CT_double))%ctype
  (fun x =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_lt x (fp64_sub DBL_MAX (fp64_of_real ((1.0)%R)))) ”
  &&  emp))
  (fun x retval =>
  (“ (fp64_eq retval (fp64_add (x) ((fp64_of_real ((1.0)%R))))) ”
  &&  emp))
  F.
End WithCEnv.
End double_add_literal.
Module float_add_int_literal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float)], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float)], (CT_basic CT_float))%ctype
  (fun x =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_lt x (fp32_sub FLT_MAX (fp32_of_real ((1.0)%R)))) ”
  &&  emp))
  (fun x retval =>
  (“ (fp32_eq retval (fp32_add (x) ((fp32_of_real ((1.0)%R))))) ”
  &&  emp))
  F.
End WithCEnv.
End float_add_int_literal.
Module float_add_literal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float)], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float)], (CT_basic CT_float))%ctype
  (fun x =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_lt x (fp32_sub FLT_MAX (fp32_of_real ((1.0)%R)))) ”
  &&  emp))
  (fun x retval =>
  (“ (fp32_eq retval (fp32_add (x) ((fp32_of_real ((1.0)%R))))) ”
  &&  emp))
  F.
End WithCEnv.
End float_add_literal.
Module double_literal_addition.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([], (CT_basic CT_double))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (TT && emp ))
  F.
End WithCEnv.
End double_literal_addition.
Module float_literal_addition.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([], (CT_basic CT_float))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (TT && emp ))
  F.
End WithCEnv.
End float_literal_addition.
Module double_literals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([], (CT_basic CT_double))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp64_eq retval (fp64_of_real ((20.0)%R))) ”
  &&  emp))
  F.
End WithCEnv.
End double_literals.
Module float_literals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([], (CT_basic CT_float))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp32_eq retval (fp32_of_real ((20.0)%R))) ”
  &&  emp))
  F.
End WithCEnv.
End float_literals.
Module double_identity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double)], (CT_basic CT_double))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_double)], (CT_basic CT_double))%ctype
  (fun x =>
  (TT && emp ))
  (fun x retval =>
  (“ (fp64_eq retval x) ”
  &&  emp))
  F.
End WithCEnv.
End double_identity.
Module float_one.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([], (CT_basic CT_float))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp32_eq retval (fp32_of_real ((1.0)%R))) ”
  &&  emp))
  F.
End WithCEnv.
End float_one.
Module int_to_float.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([i32], (CT_basic CT_float))%ctype
  (fun x =>
  (“ (x >= 0) ”
  &&  “ (x <= 16777216) ”
  &&  emp))
  (fun x retval =>
  (“ (fp32_eq retval (Z_to_fp32 (x))) ”
  &&  emp))
  F.
End WithCEnv.
End int_to_float.
Module float_one_from_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([], (CT_basic CT_float))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp32_eq retval (fp32_of_real ((1.0)%R))) ”
  &&  emp))
  F.
End WithCEnv.
End float_one_from_int.
Module float_identity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_float)], (CT_basic CT_float))%ctype :=
  fun F =>
HoareFun ([(CT_basic CT_float)], (CT_basic CT_float))%ctype
  (fun x =>
  (TT && emp ))
  (fun x retval =>
  (“ (fp32_eq retval x) ”
  &&  emp))
  F.
End WithCEnv.
End float_identity.
End Specs.

Module FnPtrSpec.
Module double_ge_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_ge_branch" ) ) Specs.double_ge_branch.default.
End WithCEnv.
End double_ge_branch.
Module double_eq_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_eq_branch" ) ) Specs.double_eq_branch.default.
End WithCEnv.
End double_eq_branch.
Module float_ne_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_ne_branch" ) ) Specs.float_ne_branch.default.
End WithCEnv.
End float_ne_branch.
Module float_lt_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_lt_branch" ) ) Specs.float_lt_branch.default.
End WithCEnv.
End float_lt_branch.
Module float_neg_involution_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_neg_involution_branch" ) ) Specs.float_neg_involution_branch.default.
End WithCEnv.
End float_neg_involution_branch.
Module double_div_self_one_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_div_self_one_branch" ) ) Specs.double_div_self_one_branch.default.
End WithCEnv.
End double_div_self_one_branch.
Module float_sub_self_zero_branch.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_sub_self_zero_branch" ) ) Specs.float_sub_self_zero_branch.default.
End WithCEnv.
End float_sub_self_zero_branch.
Module double_literal_div_exact.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_literal_div_exact" ) ) Specs.double_literal_div_exact.default.
End WithCEnv.
End double_literal_div_exact.
Module float_literal_mul_exact.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_literal_mul_exact" ) ) Specs.float_literal_mul_exact.default.
End WithCEnv.
End float_literal_mul_exact.
Module double_mul_add_chain.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_mul_add_chain" ) ) Specs.double_mul_add_chain.default.
End WithCEnv.
End double_mul_add_chain.
Module float_add_sub_chain.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_add_sub_chain" ) ) Specs.float_add_sub_chain.default.
End WithCEnv.
End float_add_sub_chain.
Module double_mixed_expression.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_mixed_expression" ) ) Specs.double_mixed_expression.default.
End WithCEnv.
End double_mixed_expression.
Module float_mixed_expression.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_mixed_expression" ) ) Specs.float_mixed_expression.default.
End WithCEnv.
End float_mixed_expression.
Module double_div.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_div" ) ) Specs.double_div.default.
End WithCEnv.
End double_div.
Module float_div.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_div" ) ) Specs.float_div.default.
End WithCEnv.
End float_div.
Module double_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_mul" ) ) Specs.double_mul.default.
End WithCEnv.
End double_mul.
Module float_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_mul" ) ) Specs.float_mul.default.
End WithCEnv.
End float_mul.
Module double_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_sub" ) ) Specs.double_sub.default.
End WithCEnv.
End double_sub.
Module float_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_sub" ) ) Specs.float_sub.default.
End WithCEnv.
End float_sub.
Module double_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_neg" ) ) Specs.double_neg.default.
End WithCEnv.
End double_neg.
Module float_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_neg" ) ) Specs.float_neg.default.
End WithCEnv.
End float_neg.
Module double_literal_arithmetic.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_literal_arithmetic" ) ) Specs.double_literal_arithmetic.default.
End WithCEnv.
End double_literal_arithmetic.
Module float_literal_arithmetic.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_literal_arithmetic" ) ) Specs.float_literal_arithmetic.default.
End WithCEnv.
End float_literal_arithmetic.
Module double_add_literal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_add_literal" ) ) Specs.double_add_literal.default.
End WithCEnv.
End double_add_literal.
Module float_add_int_literal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_add_int_literal" ) ) Specs.float_add_int_literal.default.
End WithCEnv.
End float_add_int_literal.
Module float_add_literal.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_add_literal" ) ) Specs.float_add_literal.default.
End WithCEnv.
End float_add_literal.
Module double_literal_addition.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_literal_addition" ) ) Specs.double_literal_addition.default.
End WithCEnv.
End double_literal_addition.
Module float_literal_addition.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_literal_addition" ) ) Specs.float_literal_addition.default.
End WithCEnv.
End float_literal_addition.
Module double_literals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_literals" ) ) Specs.double_literals.default.
End WithCEnv.
End double_literals.
Module float_literals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_literals" ) ) Specs.float_literals.default.
End WithCEnv.
End float_literals.
Module double_identity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_identity" ) ) Specs.double_identity.default.
End WithCEnv.
End double_identity.
Module float_one.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_one" ) ) Specs.float_one.default.
End WithCEnv.
End float_one.
Module int_to_float.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "int_to_float" ) ) Specs.int_to_float.default.
End WithCEnv.
End int_to_float.
Module float_one_from_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_one_from_int" ) ) Specs.float_one_from_int.default.
End WithCEnv.
End float_one_from_int.
Module float_identity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_identity" ) ) Specs.float_identity.default.
End WithCEnv.
End float_identity.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
