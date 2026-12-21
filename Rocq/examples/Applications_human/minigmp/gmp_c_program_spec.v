From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.Verification Require Import SpecImplementation.
From SimpleC.EE.Applications_human.minigmp Require Export gmp_c_program.
Require Import SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minigmp.GmpAux SimpleC.EE.Applications_human.minigmp.GmpNumber.
Import Aux.
Module Export ProgramPredicates := gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_abs_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
ALL (l: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )))
  (fun '((_ as r), ((_ as a), (_ as b))) retval =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )))
  F.
End WithCEnv.
End mpz_abs_sub.
Module mpz_abs_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
ALL (l: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )))
  (fun '((_ as r), ((_ as a), (_ as b))) retval =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )))
  F.
End WithCEnv.
End mpz_abs_add.
Module mpn_mul_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as vl)))) =>
  (“ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as vl)))) retval =>
  (EX (l': (@list Z))  (val': Z) ,
  “ (((@Zlength Z) (l')) = n) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val') ”
  &&  “ ((val' + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l)) * vl )) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.full rp n l' )))
  F.
End WithCEnv.
End mpn_mul_1.
Module gmp_umul_ppmm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; u32; u32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32; u32; u32], void)%ctype
  (fun '((_ as w0), ((_ as w1), ((_ as u), (_ as v)))) =>
  (((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)))
  (fun '((_ as w0), ((_ as w1), ((_ as u), (_ as v)))) (_ : unit) =>
  (EX (w0_value: Z)  (w1_value: Z) ,
  “ (((w1_value * UINT_MOD ) + w0_value ) = (u * v )) ”
  &&  ((w0) # UInt  |-> w0_value)
  **  ((w1) # UInt  |-> w1_value)))
  F.
End WithCEnv.
End gmp_umul_ppmm.
Module mrz_realloc_if.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mrz_realloc_if.default.
End WithCEnv.
End mrz_realloc_if.
Module mpz_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpz_realloc.default.
End WithCEnv.
End mpz_realloc.
Module mpz_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
ALL (l: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n - m ) )))
  F.
End WithCEnv.
End mpz_sub.
Module mpz_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
ALL (l: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n + m ) )))
  F.
End WithCEnv.
End mpz_add.
Module mpz_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u m )
  **  (store_Z v n )))
  F.
End WithCEnv.
End mpz_swap.
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpz_neg.default.
End WithCEnv.
End mpz_neg.
Module mpz_sgn.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], i32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpz_sgn.default.
End WithCEnv.
End mpz_sgn.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpz_clear.default.
End WithCEnv.
End mpz_clear.
Module mpn_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition implementation : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) =>
  (“ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )))
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )))
  F.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_sub.default.
#[global] Instance instance_implementation :
  SpecImplementation CEnv "mpn_sub"%string "implementation"%string (naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype) :=
  {| implementation_spec := implementation |}.
End WithCEnv.
End mpn_sub.
Module mpn_sub_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition implementation : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r: Z) ,
  “ ((val_r - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r n )))
  F.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_sub_n.default.
#[global] Instance instance_implementation :
  SpecImplementation CEnv "mpn_sub_n"%string "implementation"%string (naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype) :=
  {| implementation_spec := implementation |}.
End WithCEnv.
End mpn_sub_n.
Module mpn_sub_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_sub_1.default.
End WithCEnv.
End mpn_sub_1.
Module mpn_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_add.default.
End WithCEnv.
End mpn_add.
Module mpn_add_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition implementation : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )))
  F.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_add_n.default.
#[global] Instance instance_implementation :
  SpecImplementation CEnv "mpn_add_n"%string "implementation"%string (naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype) :=
  {| implementation_spec := implementation |}.
End WithCEnv.
End mpn_add_n.
Module mpn_add_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_add_1.default.
End WithCEnv.
End mpn_add_1.
Module mpn_normalized_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32], i32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_normalized_size.default.
End WithCEnv.
End mpn_normalized_size.
Module mpn_cmp4.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32;  * u32; i32], i32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_cmp4.default.
End WithCEnv.
End mpn_cmp4.
Module mpn_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32], i32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_cmp.default.
End WithCEnv.
End mpn_cmp.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_copyi.default.
End WithCEnv.
End mpn_copyi.
Module gmp_free_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32], void)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.gmp_free_limbs.default.
End WithCEnv.
End gmp_free_limbs.
Module gmp_realloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32; i32],  * u32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.gmp_realloc_limbs.default.
End WithCEnv.
End gmp_realloc_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * u32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.gmp_alloc_limbs.default.
End WithCEnv.
End gmp_alloc_limbs.
Module mpz_srcptr_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "__mpz_struct";  *  * struct "__mpz_struct"], void)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpz_srcptr_swap.default.
End WithCEnv.
End mpz_srcptr_swap.
Module mp_ptr_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * u32;  *  * u32], void)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mp_ptr_swap.default.
End WithCEnv.
End mp_ptr_swap.
Module int_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.int_swap.default.
End WithCEnv.
End int_swap.
Module gmp_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.gmp_cmp.default.
End WithCEnv.
End gmp_cmp.
Module gmp_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.gmp_max.default.
End WithCEnv.
End gmp_max.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.gmp_abs.default.
End WithCEnv.
End gmp_abs.
End Specs.

Module FnPtrSpec.
Module mpz_abs_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_abs_sub" ) ) Specs.mpz_abs_sub.default.
End WithCEnv.
End mpz_abs_sub.
Module mpz_abs_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_abs_add" ) ) Specs.mpz_abs_add.default.
End WithCEnv.
End mpz_abs_add.
Module mpn_mul_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_mul_1" ) ) Specs.mpn_mul_1.default.
End WithCEnv.
End mpn_mul_1.
Module gmp_umul_ppmm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_umul_ppmm" ) ) Specs.gmp_umul_ppmm.default.
End WithCEnv.
End gmp_umul_ppmm.
Module mrz_realloc_if.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mrz_realloc_if.default.
End WithCEnv.
End mrz_realloc_if.
Module mpz_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpz_realloc.default.
End WithCEnv.
End mpz_realloc.
Module mpz_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_sub" ) ) Specs.mpz_sub.default.
End WithCEnv.
End mpz_sub.
Module mpz_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_add" ) ) Specs.mpz_add.default.
End WithCEnv.
End mpz_add.
Module mpz_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_swap" ) ) Specs.mpz_swap.default.
End WithCEnv.
End mpz_swap.
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpz_neg.default.
End WithCEnv.
End mpz_neg.
Module mpz_sgn.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpz_sgn.default.
End WithCEnv.
End mpz_sgn.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpz_clear.default.
End WithCEnv.
End mpz_clear.
Module mpn_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition implementation : Assertion :=
  func_ptr_spec ( &( "mpn_sub" ) ) Specs.mpn_sub.implementation.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpn_sub.default.
End WithCEnv.
End mpn_sub.
Module mpn_sub_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition implementation : Assertion :=
  func_ptr_spec ( &( "mpn_sub_n" ) ) Specs.mpn_sub_n.implementation.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpn_sub_n.default.
End WithCEnv.
End mpn_sub_n.
Module mpn_sub_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpn_sub_1.default.
End WithCEnv.
End mpn_sub_1.
Module mpn_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpn_add.default.
End WithCEnv.
End mpn_add.
Module mpn_add_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition implementation : Assertion :=
  func_ptr_spec ( &( "mpn_add_n" ) ) Specs.mpn_add_n.implementation.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpn_add_n.default.
End WithCEnv.
End mpn_add_n.
Module mpn_add_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpn_add_1.default.
End WithCEnv.
End mpn_add_1.
Module mpn_normalized_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpn_normalized_size.default.
End WithCEnv.
End mpn_normalized_size.
Module mpn_cmp4.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpn_cmp4.default.
End WithCEnv.
End mpn_cmp4.
Module mpn_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpn_cmp.default.
End WithCEnv.
End mpn_cmp.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpn_copyi.default.
End WithCEnv.
End mpn_copyi.
Module gmp_free_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.gmp_free_limbs.default.
End WithCEnv.
End gmp_free_limbs.
Module gmp_realloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.gmp_realloc_limbs.default.
End WithCEnv.
End gmp_realloc_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.gmp_alloc_limbs.default.
End WithCEnv.
End gmp_alloc_limbs.
Module mpz_srcptr_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mpz_srcptr_swap.default.
End WithCEnv.
End mpz_srcptr_swap.
Module mp_ptr_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.mp_ptr_swap.default.
End WithCEnv.
End mp_ptr_swap.
Module int_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.int_swap.default.
End WithCEnv.
End int_swap.
Module gmp_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.gmp_cmp.default.
End WithCEnv.
End gmp_cmp.
Module gmp_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.gmp_max.default.
End WithCEnv.
End gmp_max.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.FnPtrSpec.gmp_abs.default.
End WithCEnv.
End gmp_abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv gmp_c_program.ProgramArch.pointer_model}.
Definition mpn_sub_sig : FuncSig := ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype.

Definition mpn_sub_implementation : naive_C_Rules.Spec mpn_sub_sig :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) =>
  (“ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )))
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )))
  F.

Definition mpn_sub_default : naive_C_Rules.Spec mpn_sub_sig :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) =>
  (“ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )))
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )))
  F.

Definition mpn_sub_n_sig : FuncSig := ([ * u32;  * u32;  * u32; i32], u32)%ctype.

Definition mpn_sub_n_implementation : naive_C_Rules.Spec mpn_sub_n_sig :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r: Z) ,
  “ ((val_r - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r n )))
  F.

Definition mpn_sub_n_default : naive_C_Rules.Spec mpn_sub_n_sig :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r: Z) ,
  “ ((val_r - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r n )))
  F.

Definition mpn_add_n_sig : FuncSig := ([ * u32;  * u32;  * u32; i32], u32)%ctype.

Definition mpn_add_n_implementation : naive_C_Rules.Spec mpn_add_n_sig :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )))
  F.

Definition mpn_add_n_default : naive_C_Rules.Spec mpn_add_n_sig :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (n >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )
  **  (mpd_store_Z UINT_MOD rp val_r_out n )))
  F.

End NamedFunctionSpecs.
