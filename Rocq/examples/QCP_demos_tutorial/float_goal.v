From Stdlib Require Import Reals.
Local Open Scope R_scope.
From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module double_ge_branch.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_double)); (CT_basic (CT_double))], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_double)); (CT_basic (CT_double))], i32)%ctype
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
End double_ge_branch.
Module double_eq_branch.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_double)); (CT_basic (CT_double))], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_double)); (CT_basic (CT_double))], i32)%ctype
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
End double_eq_branch.
Module float_ne_branch.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float)); (CT_basic (CT_float))], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float)); (CT_basic (CT_float))], i32)%ctype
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
End float_ne_branch.
Module float_lt_branch.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float)); (CT_basic (CT_float))], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float)); (CT_basic (CT_float))], i32)%ctype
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
End float_lt_branch.
Module float_neg_involution_branch.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float))], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float))], i32)%ctype
  (fun x =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite (fp32_neg (x)) ) ”
  &&  “ (fp32_isFinite (fp32_neg ((fp32_neg (x)))) ) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = 1) ”
  &&  emp))
  F.
End float_neg_involution_branch.
Module double_div_self_one_branch.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_double))], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_double))], i32)%ctype
  (fun x =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_ne x (fp64_of_real ((0.0)%R)) ) ”
  &&  “ (fp64_isFinite (fp64_div (x) (x)) ) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = 1) ”
  &&  emp))
  F.
End double_div_self_one_branch.
Module float_sub_self_zero_branch.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float))], i32)%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float))], i32)%ctype
  (fun x =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite (fp32_sub (x) (x)) ) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = 1) ”
  &&  emp))
  F.
End float_sub_self_zero_branch.
Module double_literal_div_exact.
Definition default : naive_C_Rules.Spec ([], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([], (CT_basic (CT_double)))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp64_eq retval (fp64_of_real ((3.0)%R))) ”
  &&  emp))
  F.
End double_literal_div_exact.
Module float_literal_mul_exact.
Definition default : naive_C_Rules.Spec ([], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([], (CT_basic (CT_float)))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp32_eq retval (fp32_of_real ((3.0)%R))) ”
  &&  emp))
  F.
End float_literal_mul_exact.
Module double_mul_add_chain.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_double)); (CT_basic (CT_double)); (CT_basic (CT_double))], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_double)); (CT_basic (CT_double)); (CT_basic (CT_double))], (CT_basic (CT_double)))%ctype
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
End double_mul_add_chain.
Module float_add_sub_chain.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float)); (CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype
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
End float_add_sub_chain.
Module double_mixed_expression.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_double)); (CT_basic (CT_double))], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_double)); (CT_basic (CT_double))], (CT_basic (CT_double)))%ctype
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
End double_mixed_expression.
Module float_mixed_expression.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite y ) ”
  &&  “ (fp32_isFinite (fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y)))) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp32_eq retval (fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y))))) ”
  &&  emp))
  F.
End float_mixed_expression.
Module double_div.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_double)); (CT_basic (CT_double))], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_double)); (CT_basic (CT_double))], (CT_basic (CT_double)))%ctype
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
End double_div.
Module float_div.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype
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
End float_div.
Module double_mul.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_double)); (CT_basic (CT_double))], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_double)); (CT_basic (CT_double))], (CT_basic (CT_double)))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_isFinite y ) ”
  &&  “ (fp64_isFinite (fp64_mul (x) (y)) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp64_eq retval (fp64_mul (x) (y))) ”
  &&  emp))
  F.
End double_mul.
Module float_mul.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite y ) ”
  &&  “ (fp32_isFinite (fp32_mul (x) (y)) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp32_eq retval (fp32_mul (x) (y))) ”
  &&  emp))
  F.
End float_mul.
Module double_sub.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_double)); (CT_basic (CT_double))], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_double)); (CT_basic (CT_double))], (CT_basic (CT_double)))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_isFinite y ) ”
  &&  “ (fp64_isFinite (fp64_sub (x) (y)) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp64_eq retval (fp64_sub (x) (y))) ”
  &&  emp))
  F.
End double_sub.
Module float_sub.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float)); (CT_basic (CT_float))], (CT_basic (CT_float)))%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_isFinite y ) ”
  &&  “ (fp32_isFinite (fp32_sub (x) (y)) ) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (fp32_eq retval (fp32_sub (x) (y))) ”
  &&  emp))
  F.
End float_sub.
Module double_neg.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_double))], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_double))], (CT_basic (CT_double)))%ctype
  (fun x =>
  (“ (fp64_isFinite x ) ”
  &&  emp))
  (fun x retval =>
  (“ (fp64_eq retval (fp64_neg (x))) ”
  &&  emp))
  F.
End double_neg.
Module float_neg.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float))], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float))], (CT_basic (CT_float)))%ctype
  (fun x =>
  (“ (fp32_isFinite x ) ”
  &&  emp))
  (fun x retval =>
  (“ (fp32_eq retval (fp32_neg (x))) ”
  &&  emp))
  F.
End float_neg.
Module double_literal_arithmetic.
Definition default : naive_C_Rules.Spec ([], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([], (CT_basic (CT_double)))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (TT && emp ))
  F.
End double_literal_arithmetic.
Module float_literal_arithmetic.
Definition default : naive_C_Rules.Spec ([], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([], (CT_basic (CT_float)))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (TT && emp ))
  F.
End float_literal_arithmetic.
Module double_add_literal.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_double))], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_double))], (CT_basic (CT_double)))%ctype
  (fun x =>
  (“ (fp64_isFinite x ) ”
  &&  “ (fp64_lt x (fp64_sub DBL_MAX (fp64_of_real ((1.0)%R)))) ”
  &&  emp))
  (fun x retval =>
  (“ (fp64_eq retval (fp64_add (x) ((fp64_of_real ((1.0)%R))))) ”
  &&  emp))
  F.
End double_add_literal.
Module float_add_int_literal.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float))], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float))], (CT_basic (CT_float)))%ctype
  (fun x =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_lt x (fp32_sub FLT_MAX (fp32_of_real ((1.0)%R)))) ”
  &&  emp))
  (fun x retval =>
  (“ (fp32_eq retval (fp32_add (x) ((fp32_of_real ((1.0)%R))))) ”
  &&  emp))
  F.
End float_add_int_literal.
Module float_add_literal.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float))], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float))], (CT_basic (CT_float)))%ctype
  (fun x =>
  (“ (fp32_isFinite x ) ”
  &&  “ (fp32_lt x (fp32_sub FLT_MAX (fp32_of_real ((1.0)%R)))) ”
  &&  emp))
  (fun x retval =>
  (“ (fp32_eq retval (fp32_add (x) ((fp32_of_real ((1.0)%R))))) ”
  &&  emp))
  F.
End float_add_literal.
Module double_literal_addition.
Definition default : naive_C_Rules.Spec ([], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([], (CT_basic (CT_double)))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (TT && emp ))
  F.
End double_literal_addition.
Module float_literal_addition.
Definition default : naive_C_Rules.Spec ([], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([], (CT_basic (CT_float)))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (TT && emp ))
  F.
End float_literal_addition.
Module double_literals.
Definition default : naive_C_Rules.Spec ([], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([], (CT_basic (CT_double)))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (TT && emp ))
  F.
End double_literals.
Module float_literals.
Definition default : naive_C_Rules.Spec ([], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([], (CT_basic (CT_float)))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (TT && emp ))
  F.
End float_literals.
Module double_identity.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_double))], (CT_basic (CT_double)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_double))], (CT_basic (CT_double)))%ctype
  (fun x =>
  (TT && emp ))
  (fun x retval =>
  (“ (fp64_eq retval x) ”
  &&  emp))
  F.
End double_identity.
Module float_one.
Definition default : naive_C_Rules.Spec ([], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([], (CT_basic (CT_float)))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp32_eq retval (fp32_of_real ((1.0)%R))) ”
  &&  emp))
  F.
End float_one.
Module int_to_float.
Definition default : naive_C_Rules.Spec ([i32], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([i32], (CT_basic (CT_float)))%ctype
  (fun x =>
  (“ (x >= 0) ”
  &&  “ (x <= 16777216) ”
  &&  emp))
  (fun x retval =>
  (“ (fp32_eq retval (Z_to_fp32 (x))) ”
  &&  emp))
  F.
End int_to_float.
Module float_one_from_int.
Definition default : naive_C_Rules.Spec ([], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([], (CT_basic (CT_float)))%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (fp32_eq retval (fp32_of_real ((1.0)%R))) ”
  &&  emp))
  F.
End float_one_from_int.
Module float_identity.
Definition default : naive_C_Rules.Spec ([(CT_basic (CT_float))], (CT_basic (CT_float)))%ctype :=
  fun F =>
HoareFun ([(CT_basic (CT_float))], (CT_basic (CT_float)))%ctype
  (fun x =>
  (TT && emp ))
  (fun x retval =>
  (“ (fp32_eq retval x) ”
  &&  emp))
  F.
End float_identity.
End Specs.

Module FnPtrSpec.
Module double_ge_branch.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_ge_branch" ) ) Specs.double_ge_branch.default.
End double_ge_branch.
Module double_eq_branch.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_eq_branch" ) ) Specs.double_eq_branch.default.
End double_eq_branch.
Module float_ne_branch.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_ne_branch" ) ) Specs.float_ne_branch.default.
End float_ne_branch.
Module float_lt_branch.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_lt_branch" ) ) Specs.float_lt_branch.default.
End float_lt_branch.
Module float_neg_involution_branch.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_neg_involution_branch" ) ) Specs.float_neg_involution_branch.default.
End float_neg_involution_branch.
Module double_div_self_one_branch.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_div_self_one_branch" ) ) Specs.double_div_self_one_branch.default.
End double_div_self_one_branch.
Module float_sub_self_zero_branch.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_sub_self_zero_branch" ) ) Specs.float_sub_self_zero_branch.default.
End float_sub_self_zero_branch.
Module double_literal_div_exact.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_literal_div_exact" ) ) Specs.double_literal_div_exact.default.
End double_literal_div_exact.
Module float_literal_mul_exact.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_literal_mul_exact" ) ) Specs.float_literal_mul_exact.default.
End float_literal_mul_exact.
Module double_mul_add_chain.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_mul_add_chain" ) ) Specs.double_mul_add_chain.default.
End double_mul_add_chain.
Module float_add_sub_chain.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_add_sub_chain" ) ) Specs.float_add_sub_chain.default.
End float_add_sub_chain.
Module double_mixed_expression.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_mixed_expression" ) ) Specs.double_mixed_expression.default.
End double_mixed_expression.
Module float_mixed_expression.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_mixed_expression" ) ) Specs.float_mixed_expression.default.
End float_mixed_expression.
Module double_div.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_div" ) ) Specs.double_div.default.
End double_div.
Module float_div.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_div" ) ) Specs.float_div.default.
End float_div.
Module double_mul.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_mul" ) ) Specs.double_mul.default.
End double_mul.
Module float_mul.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_mul" ) ) Specs.float_mul.default.
End float_mul.
Module double_sub.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_sub" ) ) Specs.double_sub.default.
End double_sub.
Module float_sub.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_sub" ) ) Specs.float_sub.default.
End float_sub.
Module double_neg.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_neg" ) ) Specs.double_neg.default.
End double_neg.
Module float_neg.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_neg" ) ) Specs.float_neg.default.
End float_neg.
Module double_literal_arithmetic.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_literal_arithmetic" ) ) Specs.double_literal_arithmetic.default.
End double_literal_arithmetic.
Module float_literal_arithmetic.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_literal_arithmetic" ) ) Specs.float_literal_arithmetic.default.
End float_literal_arithmetic.
Module double_add_literal.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_add_literal" ) ) Specs.double_add_literal.default.
End double_add_literal.
Module float_add_int_literal.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_add_int_literal" ) ) Specs.float_add_int_literal.default.
End float_add_int_literal.
Module float_add_literal.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_add_literal" ) ) Specs.float_add_literal.default.
End float_add_literal.
Module double_literal_addition.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_literal_addition" ) ) Specs.double_literal_addition.default.
End double_literal_addition.
Module float_literal_addition.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_literal_addition" ) ) Specs.float_literal_addition.default.
End float_literal_addition.
Module double_literals.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_literals" ) ) Specs.double_literals.default.
End double_literals.
Module float_literals.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_literals" ) ) Specs.float_literals.default.
End float_literals.
Module double_identity.
Definition default : Assertion :=
  func_ptr_spec ( &( "double_identity" ) ) Specs.double_identity.default.
End double_identity.
Module float_one.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_one" ) ) Specs.float_one.default.
End float_one.
Module int_to_float.
Definition default : Assertion :=
  func_ptr_spec ( &( "int_to_float" ) ) Specs.int_to_float.default.
End int_to_float.
Module float_one_from_int.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_one_from_int" ) ) Specs.float_one_from_int.default.
End float_one_from_int.
Module float_identity.
Definition default : Assertion :=
  func_ptr_spec ( &( "float_identity" ) ) Specs.float_identity.default.
End float_identity.
End FnPtrSpec.

(*----- Function float_identity -----*)

Definition float_identity_return_wit_1 :=
forall (x: fp32) ,
  TT && emp 
|--
  “ (fp32_eq x x) ”
  &&  emp
.

(*----- Function float_one_from_int -----*)

Definition float_one_from_int_safety_wit_1 :=
  TT && emp 
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition float_one_from_int_return_wit_1 :=
  TT && emp 
|--
  “ (fp32_eq (Z_to_fp32 (1)) (fp32_of_real ((1.0)%R))) ”
  &&  emp
.

(*----- Function int_to_float -----*)

Definition int_to_float_return_wit_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (x <= 16777216)),
  TT && emp 
|--
  “ (fp32_eq (Z_to_fp32 (x)) (Z_to_fp32 (x))) ”
  &&  emp
.

(*----- Function float_one -----*)

Definition float_one_return_wit_1 :=
  TT && emp 
|--
  “ (fp32_eq (fp32_of_real ((1.0)%R)) (fp32_of_real ((1.0)%R))) ”
  &&  emp
.

(*----- Function double_identity -----*)

Definition double_identity_return_wit_1 :=
forall (x: fp64) ,
  TT && emp 
|--
  “ (fp64_eq x x) ”
  &&  emp
.

(*----- Function float_literals -----*)

Definition float_literals_return_wit_1 :=
  TT && emp 
|--
  “ (fp32_eq (fp32_of_real ((2E+1)%R)) (fp32_of_real ((20.0)%R))) ”
  &&  emp
.

(*----- Function double_literals -----*)

Definition double_literals_return_wit_1 :=
  TT && emp 
|--
  “ (fp64_eq (fp64_of_real ((2E+1)%R)) (fp64_of_real ((20.0)%R))) ”
  &&  emp
.

(*----- Function float_literal_addition -----*)

Definition float_literal_addition_return_wit_1 :=
  TT && emp 
|--
  TT && emp 
.

(*----- Function double_literal_addition -----*)

Definition double_literal_addition_return_wit_1 :=
  TT && emp 
|--
  TT && emp 
.

(*----- Function float_add_literal -----*)

Definition float_add_literal_return_wit_1 :=
forall (x: fp32)  (PreH1 : (fp32_isFinite x )) (PreH2 : (fp32_lt x (fp32_sub FLT_MAX (fp32_of_real ((1.0)%R))))),
  TT && emp 
|--
  “ (fp32_eq (fp32_add (x) ((fp32_of_real ((1.0)%R)))) (fp32_add (x) ((fp32_of_real ((1.0)%R))))) ”
  &&  emp
.

(*----- Function float_add_int_literal -----*)

Definition float_add_int_literal_safety_wit_1 :=
forall (x: fp32)  (PreH1 : (fp32_isFinite x )) (PreH2 : (fp32_lt x (fp32_sub FLT_MAX (fp32_of_real ((1.0)%R))))),
  ((( &( "x" ) )) # Float  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition float_add_int_literal_return_wit_1 :=
forall (x: fp32)  (PreH1 : (fp32_isFinite x )) (PreH2 : (fp32_lt x (fp32_sub FLT_MAX (fp32_of_real ((1.0)%R))))),
  TT && emp 
|--
  “ (fp32_eq (fp32_add (x) ((Z_to_fp32 (1)))) (fp32_add (x) ((fp32_of_real ((1.0)%R))))) ”
  &&  emp
.

(*----- Function double_add_literal -----*)

Definition double_add_literal_return_wit_1 :=
forall (x: fp64)  (PreH1 : (fp64_isFinite x )) (PreH2 : (fp64_lt x (fp64_sub DBL_MAX (fp64_of_real ((1.0)%R))))),
  TT && emp 
|--
  “ (fp64_eq (fp64_add (x) ((fp64_of_real ((1.0)%R)))) (fp64_add (x) ((fp64_of_real ((1.0)%R))))) ”
  &&  emp
.

(*----- Function float_literal_arithmetic -----*)

Definition float_literal_arithmetic_return_wit_1 :=
  TT && emp 
|--
  “ (fp32_eq (fp32_div ((fp32_mul ((fp32_add ((fp32_of_real ((1.0)%R))) ((fp32_of_real ((2.0)%R))))) ((fp32_sub ((fp32_of_real ((3.0)%R))) ((fp32_of_real ((4.0)%R))))))) ((fp32_of_real ((5.0)%R)))) (fp32_div ((fp32_mul ((fp32_add ((fp32_of_real ((1.0)%R))) ((fp32_of_real ((2.0)%R))))) ((fp32_sub ((fp32_of_real ((3.0)%R))) ((fp32_of_real ((4.0)%R))))))) ((fp32_of_real ((5.0)%R))))) ”
  &&  emp
.

(*----- Function double_literal_arithmetic -----*)

Definition double_literal_arithmetic_return_wit_1 :=
  TT && emp 
|--
  “ (fp64_eq (fp64_div ((fp64_mul ((fp64_add ((fp64_of_real ((1.0)%R))) ((fp64_of_real ((2.0)%R))))) ((fp64_sub ((fp64_of_real ((3.0)%R))) ((fp64_of_real ((4.0)%R))))))) ((fp64_of_real ((5.0)%R)))) (fp64_div ((fp64_mul ((fp64_add ((fp64_of_real ((1.0)%R))) ((fp64_of_real ((2.0)%R))))) ((fp64_sub ((fp64_of_real ((3.0)%R))) ((fp64_of_real ((4.0)%R))))))) ((fp64_of_real ((5.0)%R))))) ”
  &&  emp
.

(*----- Function float_neg -----*)

Definition float_neg_return_wit_1 :=
forall (x: fp32)  (PreH1 : (fp32_isFinite x )),
  TT && emp 
|--
  “ (fp32_eq (fp32_neg (x)) (fp32_neg (x))) ”
  &&  emp
.

(*----- Function double_neg -----*)

Definition double_neg_return_wit_1 :=
forall (x: fp64)  (PreH1 : (fp64_isFinite x )),
  TT && emp 
|--
  “ (fp64_eq (fp64_neg (x)) (fp64_neg (x))) ”
  &&  emp
.

(*----- Function float_sub -----*)

Definition float_sub_return_wit_1 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_isFinite x )) (PreH2 : (fp32_isFinite y )) (PreH3 : (fp32_isFinite (fp32_sub (x) (y)) )),
  TT && emp 
|--
  “ (fp32_eq (fp32_sub (x) (y)) (fp32_sub (x) (y))) ”
  &&  emp
.

(*----- Function double_sub -----*)

Definition double_sub_return_wit_1 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_isFinite x )) (PreH2 : (fp64_isFinite y )) (PreH3 : (fp64_isFinite (fp64_sub (x) (y)) )),
  TT && emp 
|--
  “ (fp64_eq (fp64_sub (x) (y)) (fp64_sub (x) (y))) ”
  &&  emp
.

(*----- Function float_mul -----*)

Definition float_mul_return_wit_1 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_isFinite x )) (PreH2 : (fp32_isFinite y )) (PreH3 : (fp32_isFinite (fp32_mul (x) (y)) )),
  TT && emp 
|--
  “ (fp32_eq (fp32_mul (x) (y)) (fp32_mul (x) (y))) ”
  &&  emp
.

(*----- Function double_mul -----*)

Definition double_mul_return_wit_1 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_isFinite x )) (PreH2 : (fp64_isFinite y )) (PreH3 : (fp64_isFinite (fp64_mul (x) (y)) )),
  TT && emp 
|--
  “ (fp64_eq (fp64_mul (x) (y)) (fp64_mul (x) (y))) ”
  &&  emp
.

(*----- Function float_div -----*)

Definition float_div_return_wit_1 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_isFinite x )) (PreH2 : (fp32_isFinite y )) (PreH3 : (fp32_ne y (fp32_of_real ((0.0)%R)) )) (PreH4 : (fp32_isFinite (fp32_div (x) (y)) )),
  TT && emp 
|--
  “ (fp32_eq (fp32_div (x) (y)) (fp32_div (x) (y))) ”
  &&  emp
.

(*----- Function double_div -----*)

Definition double_div_return_wit_1 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_isFinite x )) (PreH2 : (fp64_isFinite y )) (PreH3 : (fp64_ne y (fp64_of_real ((0.0)%R)) )) (PreH4 : (fp64_isFinite (fp64_div (x) (y)) )),
  TT && emp 
|--
  “ (fp64_eq (fp64_div (x) (y)) (fp64_div (x) (y))) ”
  &&  emp
.

(*----- Function float_mixed_expression -----*)

Definition float_mixed_expression_return_wit_1 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_isFinite x )) (PreH2 : (fp32_isFinite y )) (PreH3 : (fp32_isFinite (fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y)))) )),
  TT && emp 
|--
  “ (fp32_eq (fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y)))) (fp32_mul ((fp32_add (x) (y))) ((fp32_sub (x) (y))))) ”
  &&  emp
.

(*----- Function double_mixed_expression -----*)

Definition double_mixed_expression_return_wit_1 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_isFinite x )) (PreH2 : (fp64_isFinite y )) (PreH3 : (fp64_isFinite (fp64_add (x) (y)) )) (PreH4 : (fp64_isFinite (fp64_sub (x) (y)) )) (PreH5 : (fp64_isFinite (fp64_mul ((fp64_add (x) (y))) ((fp64_sub (x) (y)))) )),
  TT && emp 
|--
  “ (fp64_eq (fp64_mul ((fp64_add (x) (y))) ((fp64_sub (x) (y)))) (fp64_mul ((fp64_add (x) (y))) ((fp64_sub (x) (y))))) ”
  &&  emp
.

(*----- Function float_add_sub_chain -----*)

Definition float_add_sub_chain_return_wit_1 :=
forall (x: fp32) (y: fp32) (z: fp32)  (PreH1 : (fp32_isFinite x )) (PreH2 : (fp32_isFinite y )) (PreH3 : (fp32_isFinite z )) (PreH4 : (fp32_isFinite (fp32_add (x) (y)) )) (PreH5 : (fp32_isFinite (fp32_sub ((fp32_add (x) (y))) (z)) )),
  TT && emp 
|--
  “ (fp32_eq (fp32_sub ((fp32_add (x) (y))) (z)) (fp32_sub ((fp32_add (x) (y))) (z))) ”
  &&  emp
.

(*----- Function double_mul_add_chain -----*)

Definition double_mul_add_chain_return_wit_1 :=
forall (x: fp64) (y: fp64) (z: fp64)  (PreH1 : (fp64_isFinite x )) (PreH2 : (fp64_isFinite y )) (PreH3 : (fp64_isFinite z )) (PreH4 : (fp64_isFinite (fp64_mul (x) (y)) )) (PreH5 : (fp64_isFinite (fp64_add ((fp64_mul (x) (y))) (z)) )),
  TT && emp 
|--
  “ (fp64_eq (fp64_add ((fp64_mul (x) (y))) (z)) (fp64_add ((fp64_mul (x) (y))) (z))) ”
  &&  emp
.

(*----- Function float_literal_mul_exact -----*)

Definition float_literal_mul_exact_return_wit_1 :=
  TT && emp 
|--
  “ (fp32_eq (fp32_mul ((fp32_of_real ((1.5)%R))) ((fp32_of_real ((2.0)%R)))) (fp32_of_real ((3.0)%R))) ”
  &&  emp
.

(*----- Function double_literal_div_exact -----*)

Definition double_literal_div_exact_return_wit_1 :=
  TT && emp 
|--
  “ (fp64_eq (fp64_div ((fp64_of_real ((7.5)%R))) ((fp64_of_real ((2.5)%R)))) (fp64_of_real ((3.0)%R))) ”
  &&  emp
.

(*----- Function float_sub_self_zero_branch -----*)

Definition float_sub_self_zero_branch_safety_wit_1 :=
forall (x: fp32)  (PreH1 : (fp32_ne (fp32_sub (x) (x)) (fp32_of_real ((0.0)%R)) )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite (fp32_sub (x) (x)) )),
  ((( &( "x" ) )) # Float  |-> x)
|--
  “ False ”
.

Definition float_sub_self_zero_branch_safety_wit_2 :=
forall (x: fp32)  (PreH1 : (fp32_eq (fp32_sub (x) (x)) (fp32_of_real ((0.0)%R)) )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite (fp32_sub (x) (x)) )),
  ((( &( "x" ) )) # Float  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition float_sub_self_zero_branch_return_wit_1 :=
forall (x: fp32)  (PreH1 : (fp32_eq (fp32_sub (x) (x)) (fp32_of_real ((0.0)%R)) )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite (fp32_sub (x) (x)) )),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  emp
.

(*----- Function double_div_self_one_branch -----*)

Definition double_div_self_one_branch_safety_wit_1 :=
forall (x: fp64)  (PreH1 : (fp64_ne (fp64_div (x) (x)) (fp64_of_real ((1.0)%R)) )) (PreH2 : (fp64_isFinite x )) (PreH3 : (fp64_ne x (fp64_of_real ((0.0)%R)) )) (PreH4 : (fp64_isFinite (fp64_div (x) (x)) )),
  ((( &( "x" ) )) # Double  |-> x)
|--
  “ False ”
.

Definition double_div_self_one_branch_safety_wit_2 :=
forall (x: fp64)  (PreH1 : (fp64_eq (fp64_div (x) (x)) (fp64_of_real ((1.0)%R)) )) (PreH2 : (fp64_isFinite x )) (PreH3 : (fp64_ne x (fp64_of_real ((0.0)%R)) )) (PreH4 : (fp64_isFinite (fp64_div (x) (x)) )),
  ((( &( "x" ) )) # Double  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition double_div_self_one_branch_return_wit_1 :=
forall (x: fp64)  (PreH1 : (fp64_eq (fp64_div (x) (x)) (fp64_of_real ((1.0)%R)) )) (PreH2 : (fp64_isFinite x )) (PreH3 : (fp64_ne x (fp64_of_real ((0.0)%R)) )) (PreH4 : (fp64_isFinite (fp64_div (x) (x)) )),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  emp
.

(*----- Function float_neg_involution_branch -----*)

Definition float_neg_involution_branch_safety_wit_1 :=
forall (x: fp32)  (PreH1 : (fp32_ne (fp32_neg ((fp32_neg (x)))) x )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite (fp32_neg (x)) )) (PreH4 : (fp32_isFinite (fp32_neg ((fp32_neg (x)))) )),
  ((( &( "x" ) )) # Float  |-> x)
|--
  “ False ”
.

Definition float_neg_involution_branch_safety_wit_2 :=
forall (x: fp32)  (PreH1 : (fp32_eq (fp32_neg ((fp32_neg (x)))) x )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite (fp32_neg (x)) )) (PreH4 : (fp32_isFinite (fp32_neg ((fp32_neg (x)))) )),
  ((( &( "x" ) )) # Float  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition float_neg_involution_branch_return_wit_1 :=
forall (x: fp32)  (PreH1 : (fp32_eq (fp32_neg ((fp32_neg (x)))) x )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite (fp32_neg (x)) )) (PreH4 : (fp32_isFinite (fp32_neg ((fp32_neg (x)))) )),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  emp
.

(*----- Function float_lt_branch -----*)

Definition float_lt_branch_safety_wit_1 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_lt x y )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite y )),
  ((( &( "x" ) )) # Float  |-> x)
  **  ((( &( "y" ) )) # Float  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition float_lt_branch_safety_wit_2 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_ge x y )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite y )),
  ((( &( "x" ) )) # Float  |-> x)
  **  ((( &( "y" ) )) # Float  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition float_lt_branch_return_wit_1 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_ge x y )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite y )),
  TT && emp 
|--
  “ (fp32_ge x y ) ”
  &&  “ (0 = 0) ”
  &&  emp
.

Definition float_lt_branch_return_wit_2 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_lt x y )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite y )),
  TT && emp 
|--
  “ (fp32_lt x y ) ”
  &&  “ (1 = 1) ”
  &&  emp
.

(*----- Function float_ne_branch -----*)

Definition float_ne_branch_safety_wit_1 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_ne x y )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite y )),
  ((( &( "x" ) )) # Float  |-> x)
  **  ((( &( "y" ) )) # Float  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition float_ne_branch_safety_wit_2 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_eq x y )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite y )),
  ((( &( "x" ) )) # Float  |-> x)
  **  ((( &( "y" ) )) # Float  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition float_ne_branch_return_wit_1 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_eq x y )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite y )),
  TT && emp 
|--
  “ (fp32_eq x y ) ”
  &&  “ (0 = 0) ”
  &&  emp
.

Definition float_ne_branch_return_wit_2 :=
forall (x: fp32) (y: fp32)  (PreH1 : (fp32_ne x y )) (PreH2 : (fp32_isFinite x )) (PreH3 : (fp32_isFinite y )),
  TT && emp 
|--
  “ (fp32_ne x y ) ”
  &&  “ (1 = 1) ”
  &&  emp
.

(*----- Function double_eq_branch -----*)

Definition double_eq_branch_safety_wit_1 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_eq x y )) (PreH2 : (fp64_isFinite x )) (PreH3 : (fp64_isFinite y )),
  ((( &( "x" ) )) # Double  |-> x)
  **  ((( &( "y" ) )) # Double  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition double_eq_branch_safety_wit_2 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_ne x y )) (PreH2 : (fp64_isFinite x )) (PreH3 : (fp64_isFinite y )),
  ((( &( "x" ) )) # Double  |-> x)
  **  ((( &( "y" ) )) # Double  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition double_eq_branch_return_wit_1 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_ne x y )) (PreH2 : (fp64_isFinite x )) (PreH3 : (fp64_isFinite y )),
  TT && emp 
|--
  “ (fp64_ne x y ) ”
  &&  “ (0 = 0) ”
  &&  emp
.

Definition double_eq_branch_return_wit_2 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_eq x y )) (PreH2 : (fp64_isFinite x )) (PreH3 : (fp64_isFinite y )),
  TT && emp 
|--
  “ (fp64_eq x y ) ”
  &&  “ (1 = 1) ”
  &&  emp
.

(*----- Function double_ge_branch -----*)

Definition double_ge_branch_safety_wit_1 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_ge x y )) (PreH2 : (fp64_isFinite x )) (PreH3 : (fp64_isFinite y )),
  ((( &( "x" ) )) # Double  |-> x)
  **  ((( &( "y" ) )) # Double  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition double_ge_branch_safety_wit_2 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_lt x y )) (PreH2 : (fp64_isFinite x )) (PreH3 : (fp64_isFinite y )),
  ((( &( "x" ) )) # Double  |-> x)
  **  ((( &( "y" ) )) # Double  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition double_ge_branch_return_wit_1 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_lt x y )) (PreH2 : (fp64_isFinite x )) (PreH3 : (fp64_isFinite y )),
  TT && emp 
|--
  “ (fp64_lt x y ) ”
  &&  “ (0 = 0) ”
  &&  emp
.

Definition double_ge_branch_return_wit_2 :=
forall (x: fp64) (y: fp64)  (PreH1 : (fp64_ge x y )) (PreH2 : (fp64_isFinite x )) (PreH3 : (fp64_isFinite y )),
  TT && emp 
|--
  “ (fp64_ge x y ) ”
  &&  “ (1 = 1) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_float_identity_return_wit_1 : float_identity_return_wit_1.
Axiom proof_of_float_one_from_int_safety_wit_1 : float_one_from_int_safety_wit_1.
Axiom proof_of_float_one_from_int_return_wit_1 : float_one_from_int_return_wit_1.
Axiom proof_of_int_to_float_return_wit_1 : int_to_float_return_wit_1.
Axiom proof_of_float_one_return_wit_1 : float_one_return_wit_1.
Axiom proof_of_double_identity_return_wit_1 : double_identity_return_wit_1.
Axiom proof_of_float_literals_return_wit_1 : float_literals_return_wit_1.
Axiom proof_of_double_literals_return_wit_1 : double_literals_return_wit_1.
Axiom proof_of_float_literal_addition_return_wit_1 : float_literal_addition_return_wit_1.
Axiom proof_of_double_literal_addition_return_wit_1 : double_literal_addition_return_wit_1.
Axiom proof_of_float_add_literal_return_wit_1 : float_add_literal_return_wit_1.
Axiom proof_of_float_add_int_literal_safety_wit_1 : float_add_int_literal_safety_wit_1.
Axiom proof_of_float_add_int_literal_return_wit_1 : float_add_int_literal_return_wit_1.
Axiom proof_of_double_add_literal_return_wit_1 : double_add_literal_return_wit_1.
Axiom proof_of_float_literal_arithmetic_return_wit_1 : float_literal_arithmetic_return_wit_1.
Axiom proof_of_double_literal_arithmetic_return_wit_1 : double_literal_arithmetic_return_wit_1.
Axiom proof_of_float_neg_return_wit_1 : float_neg_return_wit_1.
Axiom proof_of_double_neg_return_wit_1 : double_neg_return_wit_1.
Axiom proof_of_float_sub_return_wit_1 : float_sub_return_wit_1.
Axiom proof_of_double_sub_return_wit_1 : double_sub_return_wit_1.
Axiom proof_of_float_mul_return_wit_1 : float_mul_return_wit_1.
Axiom proof_of_double_mul_return_wit_1 : double_mul_return_wit_1.
Axiom proof_of_float_div_return_wit_1 : float_div_return_wit_1.
Axiom proof_of_double_div_return_wit_1 : double_div_return_wit_1.
Axiom proof_of_float_mixed_expression_return_wit_1 : float_mixed_expression_return_wit_1.
Axiom proof_of_double_mixed_expression_return_wit_1 : double_mixed_expression_return_wit_1.
Axiom proof_of_float_add_sub_chain_return_wit_1 : float_add_sub_chain_return_wit_1.
Axiom proof_of_double_mul_add_chain_return_wit_1 : double_mul_add_chain_return_wit_1.
Axiom proof_of_float_literal_mul_exact_return_wit_1 : float_literal_mul_exact_return_wit_1.
Axiom proof_of_double_literal_div_exact_return_wit_1 : double_literal_div_exact_return_wit_1.
Axiom proof_of_float_sub_self_zero_branch_safety_wit_1 : float_sub_self_zero_branch_safety_wit_1.
Axiom proof_of_float_sub_self_zero_branch_safety_wit_2 : float_sub_self_zero_branch_safety_wit_2.
Axiom proof_of_float_sub_self_zero_branch_return_wit_1 : float_sub_self_zero_branch_return_wit_1.
Axiom proof_of_double_div_self_one_branch_safety_wit_1 : double_div_self_one_branch_safety_wit_1.
Axiom proof_of_double_div_self_one_branch_safety_wit_2 : double_div_self_one_branch_safety_wit_2.
Axiom proof_of_double_div_self_one_branch_return_wit_1 : double_div_self_one_branch_return_wit_1.
Axiom proof_of_float_neg_involution_branch_safety_wit_1 : float_neg_involution_branch_safety_wit_1.
Axiom proof_of_float_neg_involution_branch_safety_wit_2 : float_neg_involution_branch_safety_wit_2.
Axiom proof_of_float_neg_involution_branch_return_wit_1 : float_neg_involution_branch_return_wit_1.
Axiom proof_of_float_lt_branch_safety_wit_1 : float_lt_branch_safety_wit_1.
Axiom proof_of_float_lt_branch_safety_wit_2 : float_lt_branch_safety_wit_2.
Axiom proof_of_float_lt_branch_return_wit_1 : float_lt_branch_return_wit_1.
Axiom proof_of_float_lt_branch_return_wit_2 : float_lt_branch_return_wit_2.
Axiom proof_of_float_ne_branch_safety_wit_1 : float_ne_branch_safety_wit_1.
Axiom proof_of_float_ne_branch_safety_wit_2 : float_ne_branch_safety_wit_2.
Axiom proof_of_float_ne_branch_return_wit_1 : float_ne_branch_return_wit_1.
Axiom proof_of_float_ne_branch_return_wit_2 : float_ne_branch_return_wit_2.
Axiom proof_of_double_eq_branch_safety_wit_1 : double_eq_branch_safety_wit_1.
Axiom proof_of_double_eq_branch_safety_wit_2 : double_eq_branch_safety_wit_2.
Axiom proof_of_double_eq_branch_return_wit_1 : double_eq_branch_return_wit_1.
Axiom proof_of_double_eq_branch_return_wit_2 : double_eq_branch_return_wit_2.
Axiom proof_of_double_ge_branch_safety_wit_1 : double_ge_branch_safety_wit_1.
Axiom proof_of_double_ge_branch_safety_wit_2 : double_ge_branch_safety_wit_2.
Axiom proof_of_double_ge_branch_return_wit_1 : double_ge_branch_return_wit_1.
Axiom proof_of_double_ge_branch_return_wit_2 : double_ge_branch_return_wit_2.

End VC_Correct.
