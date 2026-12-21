From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.stock_trading Require Export stock_trading_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.stock_trading.stock_trading_lib.
Module Export ProgramPredicates := stock_trading_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module maximum_profit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (ap_l: (@list Z)),
ALL (bp_l: (@list Z)),
ALL (buy_l: (@list Z)),
ALL (sell_l: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as days), ((_ as max_stock), ((_ as wait_days), ((_ as ap), ((_ as bp), ((_ as buy_limit), (_ as sell_limit))))))) =>
  (“ (1 <= days) ”
  &&  “ (days <= 990) ”
  &&  “ (1 <= max_stock) ”
  &&  “ (max_stock <= 990) ”
  &&  “ (0 <= wait_days) ”
  &&  “ (wait_days < days) ”
  &&  “ (((@Zlength Z) (ap_l)) = days) ”
  &&  “ (((@Zlength Z) (bp_l)) = days) ”
  &&  “ (((@Zlength Z) (buy_l)) = days) ”
  &&  “ (((@Zlength Z) (sell_l)) = days) ”
  &&  “ ((@Forall Z) (Z.le (1)) bp_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) ap_l ) ”
  &&  “ ((@Forall2 Z Z) Z.le bp_l ap_l ) ”
  &&  “ ((@Forall Z) (Z.le (1)) buy_l ) ”
  &&  “ ((@Forall Z) (Z.ge (max_stock)) buy_l ) ”
  &&  “ ((@Forall Z) (Z.le (1)) sell_l ) ”
  &&  “ ((@Forall Z) (Z.ge (max_stock)) sell_l ) ”
  &&  (IntArray.full ap days ap_l )
  **  (IntArray.full bp days bp_l )
  **  (IntArray.full buy_limit days buy_l )
  **  (IntArray.full sell_limit days sell_l )))
  (fun '((_ as days), ((_ as max_stock), ((_ as wait_days), ((_ as ap), ((_ as bp), ((_ as buy_limit), (_ as sell_limit))))))) retval =>
  (“ (StockMaximumProfit ap_l bp_l buy_l sell_l days max_stock wait_days retval ) ”
  &&  (IntArray.full ap days ap_l )
  **  (IntArray.full bp days bp_l )
  **  (IntArray.full buy_limit days buy_l )
  **  (IntArray.full sell_limit days sell_l )))
  F.
End WithCEnv.
End maximum_profit.
Module stock_init_storage.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as storage), (_ as length)) =>
  (“ (0 <= length) ”
  &&  “ (length <= 982081) ”
  &&  (IntArray.undef_full storage length )))
  (fun '((_ as storage), (_ as length)) (_ : unit) =>
  (EX (cells: (@list Z)) ,
  “ (((@Zlength Z) (cells)) = length) ”
  &&  (IntArray.full storage length cells )))
  F.
End WithCEnv.
End stock_init_storage.
End Specs.

Module FnPtrSpec.
Module maximum_profit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "maximum_profit" ) ) Specs.maximum_profit.default.
End WithCEnv.
End maximum_profit.
Module stock_init_storage.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "stock_init_storage" ) ) Specs.stock_init_storage.default.
End WithCEnv.
End stock_init_storage.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
