From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpz_make_odd_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpz_make_odd_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_make_odd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], u64)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct"], u64)%ctype
  (fun r =>
  (“ (z > 0) ”
  &&  (store_Z r z )))
  (fun r retval =>
  (EX (odd: Z) ,
  “ (0 <= retval) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (z = (odd * (Z.pow (2) (retval)) )) ”
  &&  (store_Z r odd )))
  F.
End WithCEnv.
End mpz_make_odd.
Module mpn_scan1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; u64], u64)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (n: Z),
HoareFun ([ * u32; u64], u64)%ctype
  (fun '((_ as ptr), (_ as bit)) =>
  (“ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (bit >= 0) ”
  &&  “ ((bit ÷ 32 ) < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_scan1_target l bit ) ”
  &&  (UIntArray.full ptr n l )))
  (fun '((_ as ptr), (_ as bit)) retval =>
  (“ (mpn_scan1_result l bit retval ) ”
  &&  “ ((retval ÷ 32 ) < n) ”
  &&  (UIntArray.full ptr n l )))
  F.
End WithCEnv.
End mpn_scan1.
Module mpn_common_scan.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Definition found : naive_C_Rules.Spec ([u32; i32;  * u32; i32; u32], u64)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (n: Z),
ALL (pos: Z),
HoareFun ([u32; i32;  * u32; i32; u32], u64)%ctype
  (fun '((_ as limb), ((_ as i), ((_ as up), ((_ as un), (_ as ux))))) =>
  (“ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (mpn_common_scan_target l limb i un ux pos ) ”
  &&  (UIntArray.full up n l )))
  (fun '((_ as limb), ((_ as i), ((_ as up), ((_ as un), (_ as ux))))) retval =>
  (“ (mpn_common_scan_result l limb i un ux pos retval ) ”
  &&  (UIntArray.full up n l )))
  F.
End WithCEnv.
End mpn_common_scan.
Module mpz_tdiv_q_2exp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Definition eq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u64], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u64], void)%ctype
  (fun '((_ as r), ((_ as u), (_ as cnt))) =>
  (“ (r = u) ”
  &&  “ (cnt >= 0) ”
  &&  “ ((cnt ÷ 32 ) <= INT_MAX) ”
  &&  (store_Z r z )))
  (fun '((_ as r), ((_ as u), (_ as cnt))) (_ : unit) =>
  (“ (r = u) ”
  &&  (store_Z r (Z.quot (z) ((Z.pow (2) (cnt)))) )))
  F.
End WithCEnv.
End mpz_tdiv_q_2exp.
Module gmp_ctz.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32], u32)%ctype :=
  fun F =>
HoareFun ([u32], u32)%ctype
  (fun x =>
  (“ (0 < x) ”
  &&  “ (x <= UINT_MAX) ”
  &&  emp))
  (fun x retval =>
  (EX (odd: Z) ,
  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (x = (odd * (Z.pow (2) (retval)) )) ”
  &&  emp))
  F.
End WithCEnv.
End gmp_ctz.
End Specs.

Module FnPtrSpec.
Module mpz_make_odd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_make_odd" ) ) Specs.mpz_make_odd.default.
End WithCEnv.
End mpz_make_odd.
Module mpn_scan1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_scan1" ) ) Specs.mpn_scan1.default.
End WithCEnv.
End mpn_scan1.
Module mpn_common_scan.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Definition found : Assertion :=
  func_ptr_spec ( &( "mpn_common_scan" ) ) Specs.mpn_common_scan.found.
End WithCEnv.
End mpn_common_scan.
Module mpz_tdiv_q_2exp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_tdiv_q_2exp" ) ) Specs.mpz_tdiv_q_2exp.eq.
End WithCEnv.
End mpz_tdiv_q_2exp.
Module gmp_ctz.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_ctz" ) ) Specs.gmp_ctz.default.
End WithCEnv.
End gmp_ctz.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_make_odd_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
