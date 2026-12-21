From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2010 Require Export paldates_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2010.paldates_lib.
Module Export ProgramPredicates := paldates_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module count_palindromic_dates.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as first), (_ as last)) =>
  (“ (10000101 <= first) ”
  &&  “ (first <= last) ”
  &&  “ (last <= 99991231) ”
  &&  “ (GregorianDate first ) ”
  &&  “ (GregorianDate last ) ”
  &&  emp))
  (fun '((_ as first), (_ as last)) retval =>
  (“ (Spec first last retval ) ”
  &&  emp))
  F.
End WithCEnv.
End count_palindromic_dates.
Module valid_month_day.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as year), ((_ as month), (_ as day))) =>
  (“ (1000 <= year) ”
  &&  “ (year <= 9999) ”
  &&  “ (0 <= month) ”
  &&  “ (month <= 99) ”
  &&  “ (0 <= day) ”
  &&  “ (day <= 99) ”
  &&  emp))
  (fun '((_ as year), ((_ as month), (_ as day))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) <-> (MonthDayValid year month day )) ”
  &&  emp))
  F.
End WithCEnv.
End valid_month_day.
Module days_in_month.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as year), (_ as month)) =>
  (“ (1000 <= year) ”
  &&  “ (year <= 9999) ”
  &&  “ (1 <= month) ”
  &&  “ (month <= 12) ”
  &&  emp))
  (fun '((_ as year), (_ as month)) retval =>
  (“ (retval = (MonthDays (year) (month))) ”
  &&  “ (28 <= retval) ”
  &&  “ (retval <= 31) ”
  &&  emp))
  F.
End WithCEnv.
End days_in_month.
Module reverse_year.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun year =>
  (“ (1000 <= year) ”
  &&  “ (year <= 9999) ”
  &&  emp))
  (fun year retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 9999) ”
  &&  “ (FourDigitReverse year retval ) ”
  &&  emp))
  F.
End WithCEnv.
End reverse_year.
End Specs.

Module FnPtrSpec.
Module count_palindromic_dates.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_palindromic_dates" ) ) Specs.count_palindromic_dates.default.
End WithCEnv.
End count_palindromic_dates.
Module valid_month_day.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "valid_month_day" ) ) Specs.valid_month_day.default.
End WithCEnv.
End valid_month_day.
Module days_in_month.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "days_in_month" ) ) Specs.days_in_month.default.
End WithCEnv.
End days_in_month.
Module reverse_year.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse_year" ) ) Specs.reverse_year.default.
End WithCEnv.
End reverse_year.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
