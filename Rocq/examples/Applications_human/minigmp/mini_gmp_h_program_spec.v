From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.Verification Require Import SpecImplementation.
From SimpleC.EE.Applications_human.minigmp Require Export mini_gmp_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minigmp.GmpAux SimpleC.EE.Applications_human.minigmp.GmpNumber.
Import Aux.
Module Export ProgramPredicates := mini_gmp_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mrz_realloc_if.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype :=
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
Module mpz_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype :=
  fun F =>
ALL (ptr: Z),
ALL (old: Z),
ALL (cap: Z),
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"; i32],  * u32)%ctype
  (fun '((_ as r), (_ as size)) =>
  (“ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun '((_ as r), (_ as size)) retval =>
  (EX (r__mp_alloc: Z) ,
  “ (same_sign n old ) ”
  &&  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (size) (1)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)))
  F.
End WithCEnv.
End mpz_realloc.
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u (-m) )
  **  (store_Z v m )))
  F.
End WithCEnv.
End mpz_neg.
Module mpz_sgn.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], i32)%ctype
  (fun u =>
  ((store_Z u n )))
  (fun u retval =>
(orp
  (“ (n < 0) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z u n ))
(orp
  (“ (n = 0) ”
  &&  “ (retval = 0) ”
  &&  (store_Z u n ))
  (“ (n > 0) ”
  &&  “ (retval = 1) ”
  &&  (store_Z u n )))))
  F.
End WithCEnv.
End mpz_sgn.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun r =>
  ((store_Z r n )))
  (fun r (_ : unit) =>
  (EX (size: Z)  (cap: Z)  (ptr: Z) ,
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  F.
End WithCEnv.
End mpz_clear.
Module mpn_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype :=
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
Definition requires_default_from_implementation
  {I : SpecImplementation CEnv "mpn_sub"%string "implementation"%string (naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype)} : Prop :=
  forall F, implementation_spec I F |-- default F.
End WithCEnv.
End mpn_sub.
Module mpn_sub_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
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
Definition requires_default_from_implementation
  {I : SpecImplementation CEnv "mpn_sub_n"%string "implementation"%string (naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype)} : Prop :=
  forall F, implementation_spec I F |-- default F.
End WithCEnv.
End mpn_sub_n.
Module mpn_sub_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
  F.
End WithCEnv.
End mpn_sub_1.
Module mpn_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) =>
  (“ (an >= bn) ”
  &&  “ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )))
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out + (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a + val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )))
  F.
End WithCEnv.
End mpn_add.
Module mpn_add_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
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
Definition requires_default_from_implementation
  {I : SpecImplementation CEnv "mpn_add_n"%string "implementation"%string (naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype)} : Prop :=
  forall F, implementation_spec I F |-- default F.
End WithCEnv.
End mpn_add_n.
Module mpn_add_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (n > 0) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' + (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val + b )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
  F.
End WithCEnv.
End mpn_add_1.
Module mpn_normalized_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32], i32)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32; i32], i32)%ctype
  (fun '((_ as xp), (_ as n)) =>
  (“ (0 <= n) ”
  &&  (mpd_store_Z UINT_MOD xp val n )))
  (fun '((_ as xp), (_ as n)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD xp val retval )
  **  (UIntArray.undef_seg xp retval n )))
  F.
End WithCEnv.
End mpn_normalized_size.
Module mpn_cmp4.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32;  * u32; i32], i32)%ctype :=
  fun F =>
ALL (val1: Z),
ALL (val2: Z),
HoareFun ([ * u32; i32;  * u32; i32], i32)%ctype
  (fun '((_ as ap), ((_ as an), ((_ as bp), (_ as bn)))) =>
  (“ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )))
  (fun '((_ as ap), ((_ as an), ((_ as bp), (_ as bn)))) retval =>
(orp
  (“ (val1 < val2) ”
  &&  “ (retval = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn ))
(orp
  (“ (val1 = val2) ”
  &&  “ (retval = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn ))
  (“ (val1 > val2) ”
  &&  “ (retval = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )))))
  F.
End WithCEnv.
End mpn_cmp4.
Module mpn_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32], i32)%ctype :=
  fun F =>
ALL (val1: Z),
ALL (val2: Z),
HoareFun ([ * u32;  * u32; i32], i32)%ctype
  (fun '((_ as ap), ((_ as bp), (_ as n))) =>
  (“ (0 <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )))
  (fun '((_ as ap), ((_ as bp), (_ as n))) retval =>
(orp
  (“ (val1 < val2) ”
  &&  “ (retval = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n ))
(orp
  (“ (val1 = val2) ”
  &&  “ (retval = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n ))
  (“ (val1 > val2) ”
  &&  “ (retval = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )))))
  F.
End WithCEnv.
End mpn_cmp.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32;  * u32; i32], void)%ctype
  (fun '((_ as d), ((_ as s), (_ as n))) =>
  ((mpd_store_Z UINT_MOD s val n )
  **  (UIntArray.undef_full d n )))
  (fun '((_ as d), ((_ as s), (_ as n))) (_ : unit) =>
  ((mpd_store_Z UINT_MOD s val n )
  **  (mpd_store_Z UINT_MOD d val n )))
  F.
End WithCEnv.
End mpn_copyi.
Module gmp_free_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (len: Z),
HoareFun ([ * u32; i32], void)%ctype
  (fun '((_ as old), (_ as size)) =>
  ((mpd_store_Z_compact UINT_MOD old n len )
  **  (UIntArray.undef_seg old len size )))
  (fun '((_ as old), (_ as size)) (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End gmp_free_limbs.
Module gmp_realloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * u32; i32; i32],  * u32)%ctype :=
  fun F =>
ALL (len: Z),
ALL (n: Z),
HoareFun ([ * u32; i32; i32],  * u32)%ctype
  (fun '((_ as old), ((_ as old_size), (_ as size))) =>
  (“ (old_size >= 0) ”
  &&  “ (size >= old_size) ”
  &&  (mpd_store_Z_compact UINT_MOD old n len )
  **  (UIntArray.undef_seg old len old_size )))
  (fun '((_ as old), ((_ as old_size), (_ as size))) retval =>
  ((mpd_store_Z_compact UINT_MOD retval n len )
  **  (UIntArray.undef_seg retval len size )))
  F.
End WithCEnv.
End gmp_realloc_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * u32)%ctype :=
  fun F =>
HoareFun ([i32],  * u32)%ctype
  (fun size =>
  (“ (size >= 0) ”
  &&  emp))
  (fun size retval =>
  ((UIntArray.undef_full retval size )))
  F.
End WithCEnv.
End gmp_alloc_limbs.
Module mpz_srcptr_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "__mpz_struct";  *  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (px: Z),
ALL (py: Z),
HoareFun ([ *  * struct "__mpz_struct";  *  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Ptr  |-> px)
  **  ((y) # Ptr  |-> py)))
  (fun '((_ as x), (_ as y)) (_ : unit) =>
  (((x) # Ptr  |-> py)
  **  ((y) # Ptr  |-> px)))
  F.
End WithCEnv.
End mpz_srcptr_swap.
Module mp_ptr_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * u32;  *  * u32], void)%ctype :=
  fun F =>
ALL (px: Z),
ALL (py: Z),
HoareFun ([ *  * u32;  *  * u32], void)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Ptr  |-> px)
  **  ((y) # Ptr  |-> py)))
  (fun '((_ as x), (_ as y)) (_ : unit) =>
  (((x) # Ptr  |-> py)
  **  ((y) # Ptr  |-> px)))
  F.
End WithCEnv.
End mp_ptr_swap.
Module int_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
ALL (px: Z),
ALL (py: Z),
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Int  |-> px)
  **  ((y) # Int  |-> py)))
  (fun '((_ as x), (_ as y)) (_ : unit) =>
  (((x) # Int  |-> py)
  **  ((y) # Int  |-> px)))
  F.
End WithCEnv.
End int_swap.
Module gmp_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (TT && emp ))
  (fun '((_ as a), (_ as b)) retval =>
(orp
  (“ (a < b) ”
  &&  “ (retval = (-1)) ”
  &&  emp)
(orp
  (“ (a = b) ”
  &&  “ (retval = 0) ”
  &&  emp)
  (“ (a > b) ”
  &&  “ (retval = 1) ”
  &&  emp))))
  F.
End WithCEnv.
End gmp_cmp.
Module gmp_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (TT && emp ))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (Z.max (a) (b))) ”
  &&  emp))
  F.
End WithCEnv.
End gmp_max.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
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
Module mrz_realloc_if.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mrz_realloc_if" ) ) Specs.mrz_realloc_if.default.
End WithCEnv.
End mrz_realloc_if.
Module mpz_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_realloc" ) ) Specs.mpz_realloc.default.
End WithCEnv.
End mpz_realloc.
Module mpz_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_neg" ) ) Specs.mpz_neg.default.
End WithCEnv.
End mpz_neg.
Module mpz_sgn.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_sgn" ) ) Specs.mpz_sgn.default.
End WithCEnv.
End mpz_sgn.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End WithCEnv.
End mpz_clear.
Module mpn_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_sub" ) ) Specs.mpn_sub.default.
End WithCEnv.
End mpn_sub.
Module mpn_sub_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_sub_n" ) ) Specs.mpn_sub_n.default.
End WithCEnv.
End mpn_sub_n.
Module mpn_sub_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_sub_1" ) ) Specs.mpn_sub_1.default.
End WithCEnv.
End mpn_sub_1.
Module mpn_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_add" ) ) Specs.mpn_add.default.
End WithCEnv.
End mpn_add.
Module mpn_add_n.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_add_n" ) ) Specs.mpn_add_n.default.
End WithCEnv.
End mpn_add_n.
Module mpn_add_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_add_1" ) ) Specs.mpn_add_1.default.
End WithCEnv.
End mpn_add_1.
Module mpn_normalized_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_normalized_size" ) ) Specs.mpn_normalized_size.default.
End WithCEnv.
End mpn_normalized_size.
Module mpn_cmp4.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_cmp4" ) ) Specs.mpn_cmp4.default.
End WithCEnv.
End mpn_cmp4.
Module mpn_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_cmp" ) ) Specs.mpn_cmp.default.
End WithCEnv.
End mpn_cmp.
Module mpn_copyi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_copyi" ) ) Specs.mpn_copyi.default.
End WithCEnv.
End mpn_copyi.
Module gmp_free_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_free_limbs" ) ) Specs.gmp_free_limbs.default.
End WithCEnv.
End gmp_free_limbs.
Module gmp_realloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_realloc_limbs" ) ) Specs.gmp_realloc_limbs.default.
End WithCEnv.
End gmp_realloc_limbs.
Module gmp_alloc_limbs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_alloc_limbs" ) ) Specs.gmp_alloc_limbs.default.
End WithCEnv.
End gmp_alloc_limbs.
Module mpz_srcptr_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_srcptr_swap" ) ) Specs.mpz_srcptr_swap.default.
End WithCEnv.
End mpz_srcptr_swap.
Module mp_ptr_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mp_ptr_swap" ) ) Specs.mp_ptr_swap.default.
End WithCEnv.
End mp_ptr_swap.
Module int_swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "int_swap" ) ) Specs.int_swap.default.
End WithCEnv.
End int_swap.
Module gmp_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_cmp" ) ) Specs.gmp_cmp.default.
End WithCEnv.
End gmp_cmp.
Module gmp_max.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_max" ) ) Specs.gmp_max.default.
End WithCEnv.
End gmp_max.
Module gmp_abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End WithCEnv.
End gmp_abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv mini_gmp_h_program.ProgramArch.pointer_model}.
Definition mpn_sub_sig : FuncSig := ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype.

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
