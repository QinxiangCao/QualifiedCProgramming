From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpz_tdiv_r_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpz_tdiv_r_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_tdiv_r.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_r_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_r_c_program.ProgramArch.pointer_model}.
Definition r_eq_n_read0 : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as n), (_ as d))) =>
  (“ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zn <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )))
  (fun '((_ as r), ((_ as n), (_ as d))) (_ : unit) =>
  (EX (qv: Z)  (rv: Z) ,
  “ (r = n) ”
  &&  “ (mpz_div_qr_math 2 zn zd qv rv ) ”
  &&  (store_Z_read0 n rv )
  **  (store_Z d zd )))
  F.
Definition r_eq_n : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as n), (_ as d))) =>
  (“ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )))
  (fun '((_ as r), ((_ as n), (_ as d))) (_ : unit) =>
(orp
  (EX (qv: Z)  (rv: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv * zd ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zd))) ”
  &&  “ (rv = 0) ”
  &&  (store_Z n rv )
  **  (store_Z d zd ))
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_2 * zd ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zd))) ”
  &&  “ (same_sign rv_2 zn ) ”
  &&  (store_Z n rv_2 )
  **  (store_Z d zd ))))
  F.
End WithCEnv.
End mpz_tdiv_r.
Module mpz_div_qr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_r_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_r_c_program.ProgramArch.pointer_model}.
Definition r_eq_n_read0 : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype :=
  fun F =>
ALL (q0: Z),
ALL (r0: Z),
ALL (n0: Z),
ALL (d0: Z),
ALL (mode0: Z),
ALL (old_q: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) =>
  (“ (q = q0) ”
  &&  “ (r = r0) ”
  &&  “ (n = n0) ”
  &&  “ (d = d0) ”
  &&  “ (mode = mode0) ”
  &&  “ (r0 = n0) ”
  &&  “ (n0 <> 0) ”
  &&  “ (zn <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (mode0 = 2) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 old_q )))
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) retval =>
  (EX (qv: Z)  (rv: Z) ,
  “ (r0 = n0) ”
  &&  “ (mpz_div_qr_math mode0 zn zd qv rv ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval rv ) ”
  &&  (store_Z_read0 n0 rv )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 qv )))
  F.
Definition r_eq_n : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype :=
  fun F =>
ALL (q0: Z),
ALL (r0: Z),
ALL (n0: Z),
ALL (d0: Z),
ALL (mode0: Z),
ALL (old_q: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) =>
  (“ (q = q0) ”
  &&  “ (r = r0) ”
  &&  “ (n = n0) ”
  &&  “ (d = d0) ”
  &&  “ (mode = mode0) ”
  &&  “ (r0 = n0) ”
  &&  “ (n0 <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (mode0 = 2) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 old_q )))
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) retval =>
  (EX (qv: Z)  (rv: Z) ,
  “ (r0 = n0) ”
  &&  “ (mpz_div_qr_math mode0 zn zd qv rv ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval rv ) ”
  &&  (store_Z n0 rv )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 qv )))
  F.
End WithCEnv.
End mpz_div_qr.
End Specs.

Module FnPtrSpec.
Module mpz_tdiv_r.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_r_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_r_c_program.ProgramArch.pointer_model}.
Definition r_eq_n_read0 : Assertion :=
  func_ptr_spec ( &( "mpz_tdiv_r" ) ) Specs.mpz_tdiv_r.r_eq_n_read0.
Definition r_eq_n : Assertion :=
  func_ptr_spec ( &( "mpz_tdiv_r" ) ) Specs.mpz_tdiv_r.r_eq_n.
End WithCEnv.
End mpz_tdiv_r.
Module mpz_div_qr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_r_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_r_c_program.ProgramArch.pointer_model}.
Definition r_eq_n_read0 : Assertion :=
  func_ptr_spec ( &( "mpz_div_qr" ) ) Specs.mpz_div_qr.r_eq_n_read0.
Definition r_eq_n : Assertion :=
  func_ptr_spec ( &( "mpz_div_qr" ) ) Specs.mpz_div_qr.r_eq_n.
End WithCEnv.
End mpz_div_qr.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_r_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_r_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
