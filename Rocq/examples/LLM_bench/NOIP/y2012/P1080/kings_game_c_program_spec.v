From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1080 Require Export kings_game_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1080.kings_game_lib.
Module Export ProgramPredicates := kings_game_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module kings_game.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (left0: (@list Z)),
ALL (right0: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as king), ((_ as left), ((_ as right), ((_ as product), ((_ as quotient), (_ as best))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= king) ”
  &&  “ (king <= 9999) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterHandsBounded n left0 right0 ) ”
  &&  (IntArray.full left n left0 )
  **  (IntArray.full right n right0 )
  **  (IntArray.undef_full product (4 * (n + 1 ) ) )
  **  (IntArray.undef_full quotient (4 * (n + 1 ) ) )
  **  (IntArray.undef_full best (4 * (n + 1 ) ) )))
  (fun '((_ as n), ((_ as king), ((_ as left), ((_ as right), ((_ as product), ((_ as quotient), (_ as best))))))) (_ : unit) =>
  (EX (l: (@list Z))  (r: (@list Z))  (p: (@list Z))  (q: (@list Z))  (b: (@list Z))  (answer: Z) ,
  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (KingsGameSpec king left0 right0 answer ) ”
  &&  “ (DecimalRep (4 * (n + 1 ) ) b answer ) ”
  &&  (IntArray.full left n l )
  **  (IntArray.full right n r )
  **  (IntArray.full product (4 * (n + 1 ) ) p )
  **  (IntArray.full quotient (4 * (n + 1 ) ) q )
  **  (IntArray.full best (4 * (n + 1 ) ) b )))
  F.
End WithCEnv.
End kings_game.
Module big_update_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (c: (@list Z)),
ALL (b: (@list Z)),
HoareFun ([i32;  * i32;  * i32], void)%ctype
  (fun '((_ as digits), ((_ as candidate), (_ as best))) =>
  (“ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  (IntArray.full candidate digits c )
  **  (IntArray.full best digits b )))
  (fun '((_ as digits), ((_ as candidate), (_ as best))) (_ : unit) =>
  (EX (output: (@list Z)) ,
  “ (DecimalRep digits c (decimal_value (c)) ) ”
  &&  “ (DecimalRep digits b (decimal_value (b)) ) ”
  &&  “ (DecimalRep digits output (Z.max ((decimal_value (c))) ((decimal_value (b)))) ) ”
  &&  (IntArray.full candidate digits c )
  **  (IntArray.full best digits output )))
  F.
End WithCEnv.
End big_update_max.
Module big_divide.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
ALL (oldq: (@list Z)),
HoareFun ([i32;  * i32; i32;  * i32], void)%ctype
  (fun '((_ as digits), ((_ as value), ((_ as divisor), (_ as quotient)))) =>
  (“ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 9999) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  (IntArray.full value digits input )
  **  (IntArray.full quotient digits oldq )))
  (fun '((_ as digits), ((_ as value), ((_ as divisor), (_ as quotient)))) (_ : unit) =>
  (EX (output: (@list Z)) ,
  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (DecimalRep digits output ((decimal_value (input)) ÷ divisor ) ) ”
  &&  (IntArray.full value digits input )
  **  (IntArray.full quotient digits output )))
  F.
End WithCEnv.
End big_divide.
Module big_multiply.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([i32;  * i32; i32], void)%ctype
  (fun '((_ as digits), ((_ as value), (_ as factor))) =>
  (“ (1 <= digits) ”
  &&  “ (digits <= 4004) ”
  &&  “ (1 <= factor) ”
  &&  “ (factor <= 9999) ”
  &&  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (((decimal_value (input)) * factor ) < (Z.pow (10) (digits))) ”
  &&  (IntArray.full value digits input )))
  (fun '((_ as digits), ((_ as value), (_ as factor))) (_ : unit) =>
  (EX (output: (@list Z)) ,
  “ (DecimalRep digits input (decimal_value (input)) ) ”
  &&  “ (DecimalRep digits output ((decimal_value (input)) * factor ) ) ”
  &&  (IntArray.full value digits output )))
  F.
End WithCEnv.
End big_multiply.
Module sort_ministers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (left0: (@list Z)),
ALL (right0: (@list Z)),
HoareFun ([i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as left), (_ as right))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterHandsBounded n left0 right0 ) ”
  &&  (IntArray.full left n left0 )
  **  (IntArray.full right n right0 )))
  (fun '((_ as n), ((_ as left), (_ as right))) (_ : unit) =>
  (EX (l: (@list Z))  (r: (@list Z)) ,
  “ (((@Zlength Z) (left0)) = n) ”
  &&  “ (((@Zlength Z) (right0)) = n) ”
  &&  “ (MinisterPermutation left0 right0 l r ) ”
  &&  “ (increasing (hand_products (l) (r)) ) ”
  &&  “ (MinisterHandsBounded n l r ) ”
  &&  (IntArray.full left n l )
  **  (IntArray.full right n r )))
  F.
End WithCEnv.
End sort_ministers.
End Specs.

Module FnPtrSpec.
Module kings_game.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "kings_game" ) ) Specs.kings_game.default.
End WithCEnv.
End kings_game.
Module big_update_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "big_update_max" ) ) Specs.big_update_max.default.
End WithCEnv.
End big_update_max.
Module big_divide.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "big_divide" ) ) Specs.big_divide.default.
End WithCEnv.
End big_divide.
Module big_multiply.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "big_multiply" ) ) Specs.big_multiply.default.
End WithCEnv.
End big_multiply.
Module sort_ministers.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_ministers" ) ) Specs.sort_ministers.default.
End WithCEnv.
End sort_ministers.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
