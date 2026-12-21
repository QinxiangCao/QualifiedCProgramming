From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1066 Require Export P1066_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1066.P1066_lib.
Module Export ProgramPredicates := P1066_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module count_increasing_radix_numbers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * (CT_array (i32) (Some 27));  * (CT_array (i32) (Some 27))], void)%ctype :=
  fun F =>
ALL (output: (@list Z)),
ALL (initial: (@list (@list Z))),
ALL (extra: (@list (@list Z))),
HoareFun ([i32; i32;  * i32;  * (CT_array (i32) (Some 27));  * (CT_array (i32) (Some 27))], void)%ctype
  (fun '((_ as k), ((_ as w), ((_ as answer), ((_ as choose), (_ as restricted))))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 9) ”
  &&  “ (1 <= w) ”
  &&  “ (w <= 30000) ”
  &&  (IntArray.full answer 27 output )
  **  (IntArray2.full choose 512 27 initial )
  **  (IntArray2.full restricted 512 27 extra )))
  (fun '((_ as k), ((_ as w), ((_ as answer), ((_ as choose), (_ as restricted))))) (_ : unit) =>
  (EX (result: (@list Z))  (rows: (@list (@list Z)))  (rest: (@list (@list Z))) ,
  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((P1066LimbValue (result)) = (P1066Count (k) (w))) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )
  **  (IntArray2.full restricted 512 27 rest )))
  F.
End WithCEnv.
End count_increasing_radix_numbers.
Module subtract_binomial.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * (CT_array (i32) (Some 27)); i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (input: (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * i32;  * (CT_array (i32) (Some 27)); i32], void)%ctype
  (fun '((_ as answer), ((_ as choose), (_ as length))) =>
  (“ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  (IntArray.full answer 27 input )
  **  (IntArray2.full choose 512 27 rows )))
  (fun '((_ as answer), ((_ as choose), (_ as length))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((P1066LimbValue (result)) = ((P1066LimbValue (input)) - (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )))
  F.
End WithCEnv.
End subtract_binomial.
Module add_binomial.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * (CT_array (i32) (Some 27)); i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (input: (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * i32;  * (CT_array (i32) (Some 27)); i32], void)%ctype
  (fun '((_ as answer), ((_ as choose), (_ as length))) =>
  (“ (0 <= length) ”
  &&  “ (length < 512) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (Znth length rows inhabitant) ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) (Znth length rows inhabitant) ) ”
  &&  “ (0 <= ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  “ (((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) ) < (Z.pow (1000000) (27))) ”
  &&  (IntArray.full answer 27 input )
  **  (IntArray2.full choose 512 27 rows )))
  (fun '((_ as answer), ((_ as choose), (_ as length))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ ((@Forall Z) (Z.le (0)) result ) ”
  &&  “ ((@Forall Z) (Z.ge (999999)) result ) ”
  &&  “ ((P1066LimbValue (result)) = ((P1066LimbValue (input)) + (P1066LimbValue ((Znth length rows inhabitant))) )) ”
  &&  (IntArray.full answer 27 result )
  **  (IntArray2.full choose 512 27 rows )))
  F.
End WithCEnv.
End add_binomial.
Module build_binomial_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * (CT_array (i32) (Some 27))], void)%ctype :=
  fun F =>
ALL (start: (@list (@list Z))),
HoareFun ([i32; i32;  * (CT_array (i32) (Some 27))], void)%ctype
  (fun '((_ as available), ((_ as limit), (_ as choose))) =>
  (“ (0 <= available) ”
  &&  “ (available <= 511) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= 511) ”
  &&  (IntArray2.full choose 512 27 start )))
  (fun '((_ as available), ((_ as limit), (_ as choose))) (_ : unit) =>
  (EX (rows: (@list (@list Z))) ,
  “ (P1066BinomialPrefix available limit rows ) ”
  &&  (IntArray2.full choose 512 27 rows )))
  F.
End WithCEnv.
End build_binomial_row.
End Specs.

Module FnPtrSpec.
Module count_increasing_radix_numbers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_increasing_radix_numbers" ) ) Specs.count_increasing_radix_numbers.default.
End WithCEnv.
End count_increasing_radix_numbers.
Module subtract_binomial.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "subtract_binomial" ) ) Specs.subtract_binomial.default.
End WithCEnv.
End subtract_binomial.
Module add_binomial.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "add_binomial" ) ) Specs.add_binomial.default.
End WithCEnv.
End add_binomial.
Module build_binomial_row.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build_binomial_row" ) ) Specs.build_binomial_row.default.
End WithCEnv.
End build_binomial_row.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
