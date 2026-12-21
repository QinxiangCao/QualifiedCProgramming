From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1083 Require Export classroom_borrowing_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1083.classroom_borrowing_lib.
Module Export ProgramPredicates := classroom_borrowing_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module first_rejected_order.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i64], i32)%ctype :=
  fun F =>
ALL (rs: (@list Z)),
ALL (ds: (@list Z)),
ALL (ss: (@list Z)),
ALL (es: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i64], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as rooms), ((_ as demand), ((_ as start), ((_ as end_), (_ as difference))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )))
  (fun '((_ as n), ((_ as m), ((_ as rooms), ((_ as demand), ((_ as start), ((_ as end_), (_ as difference))))))) retval =>
  (“ (Spec rs ds ss es retval ) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )))
  F.
End WithCEnv.
End first_rejected_order.
Module can_accept_orders.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i64], i32)%ctype :=
  fun F =>
ALL (rs: (@list Z)),
ALL (ds: (@list Z)),
ALL (ss: (@list Z)),
ALL (es: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i64], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as count), ((_ as rooms), ((_ as demand), ((_ as start), ((_ as end_), (_ as difference)))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= m) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )))
  (fun '((_ as n), ((_ as m), ((_ as count), ((_ as rooms), ((_ as demand), ((_ as start), ((_ as end_), (_ as difference)))))))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) -> (OrdersFit rs ds ss es count )) ”
  &&  “ ((retval = 0) -> ~((OrdersFit rs ds ss es count ))) ”
  &&  “ (Pre n m rs ds ss es ) ”
  &&  (IntArray.full rooms n rs )
  **  (IntArray.full demand m ds )
  **  (IntArray.full start m ss )
  **  (IntArray.full end_ m es )
  **  (Int64Array.undef_full difference (n + 1 ) )))
  F.
End WithCEnv.
End can_accept_orders.
End Specs.

Module FnPtrSpec.
Module first_rejected_order.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "first_rejected_order" ) ) Specs.first_rejected_order.default.
End WithCEnv.
End first_rejected_order.
Module can_accept_orders.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "can_accept_orders" ) ) Specs.can_accept_orders.default.
End WithCEnv.
End can_accept_orders.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
