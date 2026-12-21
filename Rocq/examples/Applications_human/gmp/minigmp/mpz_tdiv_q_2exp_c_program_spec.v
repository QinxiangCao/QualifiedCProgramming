From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.minigmp Require Export mpz_tdiv_q_2exp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export ProgramPredicates := mpz_tdiv_q_2exp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_tdiv_q_2exp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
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
Module mpz_div_q_2exp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition eq_trunc : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u64; i32], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u64; i32], void)%ctype
  (fun '((_ as q), ((_ as u), ((_ as bit_index), (_ as mode)))) =>
  (“ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  (store_Z q z )))
  (fun '((_ as q), ((_ as u), ((_ as bit_index), (_ as mode)))) (_ : unit) =>
  (“ (q = u) ”
  &&  (store_Z q (Z.quot (z) ((Z.pow (2) (bit_index)))) )))
  F.
End WithCEnv.
End mpz_div_q_2exp.
Module mpn_rshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition shifted : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (l_up: (@list Z)),
ALL (off: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) =>
  (“ (n > 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (off >= 0) ”
  &&  “ (1 <= cnt) ”
  &&  “ (cnt < 32) ”
  &&  “ (up = (rp + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l_up)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l_up ) ”
  &&  (UIntArray.full rp (n + off ) l_up )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as cnt)))) retval =>
  (EX (l_out: (@list Z)) ,
  “ (((@Zlength Z) (l_out)) = n) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (off) (l_up) (0)) * (Z.pow (2) ((32 - cnt ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (off) ((off + n )) (l_up)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (cnt)) ) + (retval ÷ (Z.pow (2) ((32 - cnt ))) ) )) ”
  &&  (UIntArray.seg rp 0 n l_out )
  **  (UIntArray.seg rp n (n + off ) ((@sublist Z) (n) ((n + off )) (l_up)) )))
  F.
End WithCEnv.
End mpn_rshift.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition shifted : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (off: Z),
HoareFun ([ * u32;  * u32; i32], void)%ctype
  (fun '((_ as d), ((_ as s), (_ as n))) =>
  (“ (n >= 0) ”
  &&  “ ((n + off ) <= INT_MAX) ”
  &&  “ (off >= 0) ”
  &&  “ (s = (d + (off * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (n + off )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full d (n + off ) l )))
  (fun '((_ as d), ((_ as s), (_ as n))) (_ : unit) =>
  ((UIntArray.seg d 0 n ((@sublist Z) (off) ((off + n )) (l)) )
  **  (UIntArray.seg d n (n + off ) ((@sublist Z) (n) ((n + off )) (l)) )))
  F.
End WithCEnv.
End mpn_copyi.
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition eq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  (“ (rop = op) ”
  &&  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  (“ (rop = op) ”
  &&  (store_Z op (-z) )))
  F.
End WithCEnv.
End mpz_neg.
Module mrz_realloc_if.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition preserving : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype :=
  fun F =>
ALL (ptr: Z),
ALL (old: Z),
ALL (cap: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct"; i32],  * u32)%ctype
  (fun '((_ as z), (_ as n)) =>
  (“ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign m old ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun '((_ as z), (_ as n)) retval =>
  (EX (z__mp_alloc: Z) ,
  “ (same_sign m old ) ”
  &&  “ (z__mp_alloc = (Z.max (n) (cap))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (cap)) )
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (z) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)))
  F.
End WithCEnv.
End mrz_realloc_if.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (INT_MIN < x) ”
  &&  “ (x <= INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Zabs (x))) ”
  &&  emp))
  F.
End WithCEnv.
End gmp_abs.
End Specs.

Module FnPtrSpec.
Module mpz_tdiv_q_2exp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_tdiv_q_2exp" ) ) Specs.mpz_tdiv_q_2exp.eq.
End WithCEnv.
End mpz_tdiv_q_2exp.
Module mpz_div_q_2exp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition eq_trunc : Assertion :=
  func_ptr_spec ( &( "mpz_div_q_2exp" ) ) Specs.mpz_div_q_2exp.eq_trunc.
End WithCEnv.
End mpz_div_q_2exp.
Module mpn_rshift.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition shifted : Assertion :=
  func_ptr_spec ( &( "mpn_rshift" ) ) Specs.mpn_rshift.shifted.
End WithCEnv.
End mpn_rshift.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition shifted : Assertion :=
  func_ptr_spec ( &( "mpn_copyi" ) ) Specs.mpn_copyi.shifted.
End WithCEnv.
End mpn_copyi.
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_neg" ) ) Specs.mpz_neg.eq.
End WithCEnv.
End mpz_neg.
Module mrz_realloc_if.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition preserving : Assertion :=
  func_ptr_spec ( &( "mrz_realloc_if" ) ) Specs.mrz_realloc_if.preserving.
End WithCEnv.
End mrz_realloc_if.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End WithCEnv.
End gmp_abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mpz_tdiv_q_2exp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
