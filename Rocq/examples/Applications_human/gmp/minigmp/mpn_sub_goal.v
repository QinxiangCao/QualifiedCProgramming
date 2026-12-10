From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_sub.
Definition rp_eq_bp : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) =>
  (“ (rp = bp) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_seg rp bn an )))
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  “ (rp = bp) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )))
  F.
Definition rp_eq_ap : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) =>
  (“ (rp = ap) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )))
  (fun '((_ as rp), ((_ as ap), ((_ as an), ((_ as bp), (_ as bn))))) retval =>
  (EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD ap val_r_out an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )))
  F.
Definition non_alias : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32; i32], u32)%ctype :=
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
End mpn_sub.
Module mpn_sub_1.
Definition rp_eq_ap : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (val: Z),
ALL (b0: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (rp = ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val' n )))
  F.
Definition non_alias : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (val: Z),
ALL (b0: Z),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) =>
  (“ (rp <> ap) ”
  &&  “ (n > 0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as ap), ((_ as n), (_ as b)))) retval =>
  (EX (val': Z) ,
  “ ((val' - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val - b0 )) ”
  &&  (mpd_store_Z UINT_MOD ap val n )
  **  (mpd_store_Z UINT_MOD rp val' n )))
  F.
End mpn_sub_1.
Module mpn_sub_n.
Definition non_alias : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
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
Definition rp_eq_ap : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (rp = ap) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r: Z) ,
  “ ((val_r - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a - val_b )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD rp val_r n )
  **  (mpd_store_Z UINT_MOD bp val_b n )))
  F.
Definition rp_eq_bp : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; i32], u32)%ctype :=
  fun F =>
ALL (val_a: Z),
ALL (val_b: Z),
HoareFun ([ * u32;  * u32;  * u32; i32], u32)%ctype
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) =>
  (“ (rp = bp) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD bp val_b n )))
  (fun '((_ as rp), ((_ as ap), ((_ as bp), (_ as n)))) retval =>
  (EX (val_r: Z) ,
  “ ((val_r - (retval * (Z.pow (UINT_MOD) (n)) ) ) = (val_a - val_b )) ”
  &&  “ (rp = bp) ”
  &&  (mpd_store_Z UINT_MOD ap val_a n )
  **  (mpd_store_Z UINT_MOD rp val_r n )))
  F.
End mpn_sub_n.
End Specs.

Module FnPtrSpec.
Module mpn_sub.
Definition rp_eq_bp : Assertion :=
  func_ptr_spec ( &( "mpn_sub" ) ) Specs.mpn_sub.rp_eq_bp.
Definition rp_eq_ap : Assertion :=
  func_ptr_spec ( &( "mpn_sub" ) ) Specs.mpn_sub.rp_eq_ap.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_sub" ) ) Specs.mpn_sub.non_alias.
End mpn_sub.
Module mpn_sub_1.
Definition rp_eq_ap : Assertion :=
  func_ptr_spec ( &( "mpn_sub_1" ) ) Specs.mpn_sub_1.rp_eq_ap.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_sub_1" ) ) Specs.mpn_sub_1.non_alias.
End mpn_sub_1.
Module mpn_sub_n.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_sub_n" ) ) Specs.mpn_sub_n.non_alias.
Definition rp_eq_ap : Assertion :=
  func_ptr_spec ( &( "mpn_sub_n" ) ) Specs.mpn_sub_n.rp_eq_ap.
Definition rp_eq_bp : Assertion :=
  func_ptr_spec ( &( "mpn_sub_n" ) ) Specs.mpn_sub_n.rp_eq_bp.
End mpn_sub_n.
End FnPtrSpec.

(*----- Function mpn_sub -----*)

Definition mpn_sub_safety_wit_1_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (an > bn)) (PreH2 : (an >= bn)) (PreH3 : (an > 0)) (PreH4 : (bn >= 0)) (PreH5 : (0 <= cy)) (PreH6 : (cy <= UINT_MAX)) (PreH7 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH8 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> cy)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  “ ((an - bn ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (an - bn )) ”
.

Definition mpn_sub_safety_wit_2_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (rp = ap)) (PreH2 : (an > bn)) (PreH3 : (an >= bn)) (PreH4 : (bn >= 0)) (PreH5 : (an <= INT_MAX)) (PreH6 : (bn <= INT_MAX)) (PreH7 : ((an - bn ) > 0)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH11 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> cy)
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
|--
  “ ((an - bn ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (an - bn )) ”
.

Definition mpn_sub_safety_wit_3_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (rp = bp)) (PreH2 : (an > bn)) (PreH3 : (an >= bn)) (PreH4 : (bn >= 0)) (PreH5 : (an <= INT_MAX)) (PreH6 : (bn <= INT_MAX)) (PreH7 : ((an - bn ) > 0)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH11 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> cy)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  “ ((an - bn ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (an - bn )) ”
.

Definition mpn_sub_entail_wit_1_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r: Z)  (PreH1 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH2 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH3 : (an >= bn)) (PreH4 : (an > 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r bn )
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
|--
  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  ((( &( "cy" ) )) # UInt  |-> retval)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r bn )
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
.

Definition mpn_sub_entail_wit_2_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r: Z)  (PreH1 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH2 : (rp = ap)) (PreH3 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH4 : (rp = ap)) (PreH5 : (an >= bn)) (PreH6 : (an > 0)) (PreH7 : (bn >= 0)) (PreH8 : (an <= INT_MAX)) (PreH9 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD rp val_r bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
|--
  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (rp = ap) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (rp = ap) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  ((( &( "cy" ) )) # UInt  |-> retval)
  **  (mpd_store_Z UINT_MOD rp val_r bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
.

Definition mpn_sub_entail_wit_3_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r: Z)  (PreH1 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH2 : (rp = bp)) (PreH3 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH4 : (rp = bp)) (PreH5 : (an >= bn)) (PreH6 : (an > 0)) (PreH7 : (bn >= 0)) (PreH8 : (an <= INT_MAX)) (PreH9 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r bn )
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.undef_seg rp bn an )
|--
  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (rp = bp) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (rp = bp) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  ((( &( "cy" ) )) # UInt  |-> retval)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r bn )
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.undef_seg rp bn an )
.

Definition mpn_sub_entail_wit_4_rp_eq_bp :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (an >= INT_MIN)) (PreH4 : (bn >= INT_MIN)) (PreH5 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH6 : (rp = bp)) (PreH7 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH8 : (rp = bp)) (PreH9 : (an >= bn)) (PreH10 : (an > 0)) (PreH11 : (bn >= 0)) (PreH12 : (an <= INT_MAX)) (PreH13 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_seg rp bn an )
|--
  EX (val_r_low: Z) ,
  “ (rp = bp) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ ((val_r_low - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (an >= INT_MIN)) (PreH4 : (bn >= INT_MIN)) (PreH5 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH6 : (rp = bp)) (PreH7 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH8 : (rp = bp)) (PreH9 : (an >= bn)) (PreH10 : (an > 0)) (PreH11 : (bn >= 0)) (PreH12 : (an <= INT_MAX)) (PreH13 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_seg rp bn an )
|--
  EX (val_r_low: Z) ,
  “ (rp = bp) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ ((val_r_low - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
).

Definition mpn_sub_entail_wit_5_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (an >= INT_MIN)) (PreH4 : (bn >= INT_MIN)) (PreH5 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH6 : (rp = ap)) (PreH7 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH8 : (rp = ap)) (PreH9 : (an >= bn)) (PreH10 : (an > 0)) (PreH11 : (bn >= 0)) (PreH12 : (an <= INT_MAX)) (PreH13 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD rp val_r bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
|--
  EX (val_r_low: Z) ,
  “ (rp = ap) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ ((val_r_low - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
.

Definition mpn_sub_entail_wit_6_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (retval: Z) (val_r: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (an <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : ((val_r - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH8 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH9 : (an >= bn)) (PreH10 : (an > 0)) (PreH11 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
|--
  EX (val_r_low: Z) ,
  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ ((val_r_low - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
.

Definition mpn_sub_entail_wit_7_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (an > bn)) (PreH2 : (rp = bp)) (PreH3 : (an >= bn)) (PreH4 : (an > 0)) (PreH5 : (bn >= 0)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH11 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  EX (val_r_low_2: Z) ,
  “ (rp = bp) ”
  &&  “ (an > bn) ”
  &&  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ ((an - bn ) > 0) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_low_2 - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low_2 bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
.

Definition mpn_sub_entail_wit_8_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (an > bn)) (PreH2 : (rp = ap)) (PreH3 : (an >= bn)) (PreH4 : (an > 0)) (PreH5 : (bn >= 0)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH11 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
|--
  EX (val_r_low_2: Z) ,
  “ (rp = ap) ”
  &&  “ (an > bn) ”
  &&  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ ((an - bn ) > 0) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_low_2 - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_low_2 bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
.

Definition mpn_sub_entail_wit_9_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z) (retval: Z) (val': Z)  (PreH1 : ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy ))) (PreH2 : (an > bn)) (PreH3 : (an >= bn)) (PreH4 : (an > 0)) (PreH5 : (bn >= 0)) (PreH6 : (0 <= cy)) (PreH7 : (cy <= UINT_MAX)) (PreH8 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH9 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
|--
  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy )) ”
  &&  “ (an > bn) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  ((( &( "cy" ) )) # UInt  |-> retval)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
.

Definition mpn_sub_entail_wit_10_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z) (retval: Z) (val': Z)  (PreH1 : ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy ))) (PreH2 : ((rp + (bn * sizeof(UINT))) = (ap + (bn * sizeof(UINT))))) (PreH3 : (rp = ap)) (PreH4 : (an > bn)) (PreH5 : (an >= bn)) (PreH6 : (bn >= 0)) (PreH7 : (an <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : ((an - bn ) > 0)) (PreH10 : (0 <= cy)) (PreH11 : (cy <= UINT_MAX)) (PreH12 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH13 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy )) ”
  &&  “ ((rp + (bn * sizeof(UINT))) = (ap + (bn * sizeof(UINT)))) ”
  &&  “ (rp = ap) ”
  &&  “ (an > bn) ”
  &&  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ ((an - bn ) > 0) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  ((( &( "cy" ) )) # UInt  |-> retval)
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
.

Definition mpn_sub_entail_wit_11_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z) (retval: Z) (val': Z)  (PreH1 : ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy ))) (PreH2 : (rp = bp)) (PreH3 : (an > bn)) (PreH4 : (an >= bn)) (PreH5 : (bn >= 0)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : ((an - bn ) > 0)) (PreH9 : (0 <= cy)) (PreH10 : (cy <= UINT_MAX)) (PreH11 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH12 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> retval)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
|--
  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy )) ”
  &&  “ (rp = bp) ”
  &&  “ (an > bn) ”
  &&  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ ((an - bn ) > 0) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  ((( &( "cy" ) )) # UInt  |-> retval)
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
.

Definition mpn_sub_entail_wit_12_1_rp_eq_bp :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z) (retval: Z) (val': Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (bn >= INT_MIN)) (PreH4 : (an >= INT_MIN)) (PreH5 : ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy ))) (PreH6 : (rp = bp)) (PreH7 : (an > bn)) (PreH8 : (an >= bn)) (PreH9 : (bn >= 0)) (PreH10 : (an <= INT_MAX)) (PreH11 : (bn <= INT_MAX)) (PreH12 : ((an - bn ) > 0)) (PreH13 : (0 <= cy)) (PreH14 : (cy <= UINT_MAX)) (PreH15 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH16 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
|--
  EX (val_r_out: Z) ,
  “ (rp = bp) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z) (retval: Z) (val': Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (bn >= INT_MIN)) (PreH4 : (an >= INT_MIN)) (PreH5 : ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy ))) (PreH6 : (rp = bp)) (PreH7 : (an > bn)) (PreH8 : (an >= bn)) (PreH9 : (bn >= 0)) (PreH10 : (an <= INT_MAX)) (PreH11 : (bn <= INT_MAX)) (PreH12 : ((an - bn ) > 0)) (PreH13 : (0 <= cy)) (PreH14 : (cy <= UINT_MAX)) (PreH15 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH16 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
|--
  EX (val_r_out: Z) ,
  “ (rp = bp) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
).

Definition mpn_sub_entail_wit_12_2_rp_eq_bp :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (an <= bn)) (PreH2 : (rp = bp)) (PreH3 : (an >= bn)) (PreH4 : (an > 0)) (PreH5 : (bn >= 0)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH11 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  EX (val_r_out: Z) ,
  “ (rp = bp) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_out - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (an <= bn)) (PreH2 : (rp = bp)) (PreH3 : (an >= bn)) (PreH4 : (an > 0)) (PreH5 : (bn >= 0)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH11 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  EX (val_r_out: Z) ,
  “ (rp = bp) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_out - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
).

Definition mpn_sub_entail_wit_13_1_rp_eq_ap :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z) (retval: Z) (val': Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (bn >= INT_MIN)) (PreH4 : (an >= INT_MIN)) (PreH5 : ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy ))) (PreH6 : ((rp + (bn * sizeof(UINT))) = (ap + (bn * sizeof(UINT))))) (PreH7 : (rp = ap)) (PreH8 : (an > bn)) (PreH9 : (an >= bn)) (PreH10 : (bn >= 0)) (PreH11 : (an <= INT_MAX)) (PreH12 : (bn <= INT_MAX)) (PreH13 : ((an - bn ) > 0)) (PreH14 : (0 <= cy)) (PreH15 : (cy <= UINT_MAX)) (PreH16 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH17 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  EX (val_r_out: Z) ,
  “ (rp = ap) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z) (retval: Z) (val': Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (bn >= INT_MIN)) (PreH4 : (an >= INT_MIN)) (PreH5 : ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy ))) (PreH6 : ((rp + (bn * sizeof(UINT))) = (ap + (bn * sizeof(UINT))))) (PreH7 : (rp = ap)) (PreH8 : (an > bn)) (PreH9 : (an >= bn)) (PreH10 : (bn >= 0)) (PreH11 : (an <= INT_MAX)) (PreH12 : (bn <= INT_MAX)) (PreH13 : ((an - bn ) > 0)) (PreH14 : (0 <= cy)) (PreH15 : (cy <= UINT_MAX)) (PreH16 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH17 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  EX (val_r_out: Z) ,
  “ (rp = ap) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
).

Definition mpn_sub_entail_wit_13_2_rp_eq_ap :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (an <= bn)) (PreH2 : (rp = ap)) (PreH3 : (an >= bn)) (PreH4 : (an > 0)) (PreH5 : (bn >= 0)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH11 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
|--
  EX (val_r_out: Z) ,
  “ (rp = ap) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_out - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (an <= bn)) (PreH2 : (rp = ap)) (PreH3 : (an >= bn)) (PreH4 : (an > 0)) (PreH5 : (bn >= 0)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH11 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
|--
  EX (val_r_out: Z) ,
  “ (rp = ap) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_out - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
).

Definition mpn_sub_return_wit_1_non_alias :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z) (retval: Z) (val': Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (bn <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bn >= INT_MIN)) (PreH6 : (an >= INT_MIN)) (PreH7 : ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy ))) (PreH8 : (an > bn)) (PreH9 : (an >= bn)) (PreH10 : (an > 0)) (PreH11 : (bn >= 0)) (PreH12 : (0 <= cy)) (PreH13 : (cy <= UINT_MAX)) (PreH14 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH15 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z) (retval: Z) (val': Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (bn <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bn >= INT_MIN)) (PreH6 : (an >= INT_MIN)) (PreH7 : ((val' - (retval * (Z.pow (UINT_MOD) ((an - bn ))) ) ) = (val_a_high - cy ))) (PreH8 : (an > bn)) (PreH9 : (an >= bn)) (PreH10 : (an > 0)) (PreH11 : (bn >= 0)) (PreH12 : (0 <= cy)) (PreH13 : (cy <= UINT_MAX)) (PreH14 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH15 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD (rp + (bn * sizeof(UINT))) val' (an - bn ) )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
).

Definition mpn_sub_return_wit_2_rp_eq_ap :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_r_out: Z) (cy: Z)  (PreH1 : (rp = ap)) (PreH2 : (0 <= cy)) (PreH3 : (cy <= UINT_MAX)) (PreH4 : ((val_r_out - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b ))),
  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  EX (val_r_out_2: Z) ,
  “ ((val_r_out_2 - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD ap val_r_out_2 an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_r_out: Z) (cy: Z)  (PreH1 : (rp = ap)) (PreH2 : (0 <= cy)) (PreH3 : (cy <= UINT_MAX)) (PreH4 : ((val_r_out - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b ))),
  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  EX (val_r_out_2: Z) ,
  “ ((val_r_out_2 - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  “ (rp = ap) ”
  &&  (mpd_store_Z UINT_MOD ap val_r_out_2 an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
).

Definition mpn_sub_return_wit_3_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (val_r_out: Z) (cy: Z)  (PreH1 : (rp = bp)) (PreH2 : (0 <= cy)) (PreH3 : (cy <= UINT_MAX)) (PreH4 : ((val_r_out - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b ))),
  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
|--
  EX (val_r_out_2: Z) ,
  “ ((val_r_out_2 - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  “ (rp = bp) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD rp val_r_out_2 an )
.

Definition mpn_sub_return_wit_4_non_alias :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (an <= bn)) (PreH2 : (an >= bn)) (PreH3 : (an > 0)) (PreH4 : (bn >= 0)) (PreH5 : (0 <= cy)) (PreH6 : (cy <= UINT_MAX)) (PreH7 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH8 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (an <= bn)) (PreH2 : (an >= bn)) (PreH3 : (an > 0)) (PreH4 : (bn >= 0)) (PreH5 : (0 <= cy)) (PreH6 : (cy <= UINT_MAX)) (PreH7 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH8 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  EX (val_r_out: Z) ,
  “ ((val_r_out - (cy * (Z.pow (UINT_MOD) (an)) ) ) = (val_a - val_b )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
).

Definition mpn_sub_partial_solve_wit_1_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (rp = ap)) (PreH2 : (an >= bn)) (PreH3 : (an > 0)) (PreH4 : (bn >= 0)) (PreH5 : (an <= INT_MAX)) (PreH6 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (rp = ap) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
.

Definition mpn_sub_partial_solve_wit_2_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (rp = bp)) (PreH2 : (an >= bn)) (PreH3 : (an > 0)) (PreH4 : (bn >= 0)) (PreH5 : (an <= INT_MAX)) (PreH6 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_seg rp bn an )
|--
  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (rp = bp) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_seg rp bn an )
.

Definition mpn_sub_partial_solve_wit_3_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an > 0)) (PreH3 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )
|--
  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a an )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )
.

Definition mpn_sub_partial_solve_wit_4_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z)  (PreH1 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH2 : (an >= bn)) (PreH3 : (an > 0)) (PreH4 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp an )
|--
  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (UIntArray.undef_full rp an )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
.

Definition mpn_sub_partial_solve_wit_5_non_alias :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z)  (PreH1 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH2 : (an >= bn)) (PreH3 : (an > 0)) (PreH4 : (bn >= 0)),
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  “ (bn >= 0) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
.

Definition mpn_sub_partial_solve_wit_6_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z)  (PreH1 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH2 : (rp = ap)) (PreH3 : (an >= bn)) (PreH4 : (an > 0)) (PreH5 : (bn >= 0)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
|--
  “ (rp = ap) ”
  &&  “ (bn >= 0) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (rp = ap) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
.

Definition mpn_sub_partial_solve_wit_7_rp_eq_bp :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z)  (PreH1 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))) (PreH2 : (rp = bp)) (PreH3 : (an >= bn)) (PreH4 : (an > 0)) (PreH5 : (bn >= 0)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (UIntArray.undef_seg rp bn an )
|--
  “ (rp = bp) ”
  &&  “ (bn >= 0) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  “ (rp = bp) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_seg rp bn an )
.

Definition mpn_sub_partial_solve_wit_8_non_alias_pure :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (an > bn)) (PreH2 : (an >= bn)) (PreH3 : (an > 0)) (PreH4 : (bn >= 0)) (PreH5 : (0 <= cy)) (PreH6 : (cy <= UINT_MAX)) (PreH7 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH8 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> cy)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  “ ((rp + (bn * sizeof(UINT))) <> (ap + (bn * sizeof(UINT)))) ”
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (cy >= 0)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (an <= INT_MAX)) (PreH4 : (bn >= INT_MIN)) (PreH5 : (an >= INT_MIN)) (PreH6 : (an > bn)) (PreH7 : (an >= bn)) (PreH8 : (an > 0)) (PreH9 : (bn >= 0)) (PreH10 : (0 <= cy)) (PreH11 : (cy <= UINT_MAX)) (PreH12 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH13 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> cy)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  “ ((rp + (bn * sizeof(UINT))) <> (ap + (bn * sizeof(UINT)))) ”
).

Definition mpn_sub_partial_solve_wit_8_non_alias_pure_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (cy >= 0)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (an <= INT_MAX)) (PreH4 : (bn >= INT_MIN)) (PreH5 : (an >= INT_MIN)) (PreH6 : (an > bn)) (PreH7 : (an >= bn)) (PreH8 : (an > 0)) (PreH9 : (bn >= 0)) (PreH10 : (0 <= cy)) (PreH11 : (cy <= UINT_MAX)) (PreH12 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH13 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> cy)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  “ ((rp + (bn * sizeof(UINT))) <> (ap + (bn * sizeof(UINT)))) ”
.

Definition mpn_sub_partial_solve_wit_8_non_alias_aux :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (an > bn)) (PreH2 : (an >= bn)) (PreH3 : (an > 0)) (PreH4 : (bn >= 0)) (PreH5 : (0 <= cy)) (PreH6 : (cy <= UINT_MAX)) (PreH7 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH8 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  “ ((rp + (bn * sizeof(UINT))) <> (ap + (bn * sizeof(UINT)))) ”
  &&  “ ((an - bn ) > 0) ”
  &&  “ (cy = cy) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ (an > bn) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
.

Definition mpn_sub_partial_solve_wit_8_non_alias := mpn_sub_partial_solve_wit_8_non_alias_pure -> mpn_sub_partial_solve_wit_8_non_alias_aux.

Definition mpn_sub_partial_solve_wit_9_rp_eq_ap :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (rp = ap)) (PreH2 : (an > bn)) (PreH3 : (an >= bn)) (PreH4 : (bn >= 0)) (PreH5 : (an <= INT_MAX)) (PreH6 : (bn <= INT_MAX)) (PreH7 : ((an - bn ) > 0)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH11 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
|--
  “ ((rp + (bn * sizeof(UINT))) = (ap + (bn * sizeof(UINT)))) ”
  &&  “ ((an - bn ) > 0) ”
  &&  “ (cy = cy) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ (rp = ap) ”
  &&  “ (an > bn) ”
  &&  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ ((an - bn ) > 0) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD bp val_b bn )
.

Definition mpn_sub_partial_solve_wit_10_rp_eq_bp_pure :=
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (rp = bp)) (PreH2 : (an > bn)) (PreH3 : (an >= bn)) (PreH4 : (bn >= 0)) (PreH5 : (an <= INT_MAX)) (PreH6 : (bn <= INT_MAX)) (PreH7 : ((an - bn ) > 0)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH11 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> cy)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  “ ((rp + (bn * sizeof(UINT))) <> (ap + (bn * sizeof(UINT)))) ”
) \/
(
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (cy >= 0)) (PreH2 : (bn >= INT_MIN)) (PreH3 : (an >= INT_MIN)) (PreH4 : (rp = bp)) (PreH5 : (an > bn)) (PreH6 : (an >= bn)) (PreH7 : (bn >= 0)) (PreH8 : (an <= INT_MAX)) (PreH9 : (bn <= INT_MAX)) (PreH10 : ((an - bn ) > 0)) (PreH11 : (0 <= cy)) (PreH12 : (cy <= UINT_MAX)) (PreH13 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH14 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> cy)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  “ ((rp + (bn * sizeof(UINT))) <> (ap + (bn * sizeof(UINT)))) ”
).

Definition mpn_sub_partial_solve_wit_10_rp_eq_bp_pure_split_goal_1 :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (cy >= 0)) (PreH2 : (bn >= INT_MIN)) (PreH3 : (an >= INT_MIN)) (PreH4 : (rp = bp)) (PreH5 : (an > bn)) (PreH6 : (an >= bn)) (PreH7 : (bn >= 0)) (PreH8 : (an <= INT_MAX)) (PreH9 : (bn <= INT_MAX)) (PreH10 : ((an - bn ) > 0)) (PreH11 : (0 <= cy)) (PreH12 : (cy <= UINT_MAX)) (PreH13 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH14 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cy" ) )) # UInt  |-> cy)
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  “ ((rp + (bn * sizeof(UINT))) <> (ap + (bn * sizeof(UINT)))) ”
.

Definition mpn_sub_partial_solve_wit_10_rp_eq_bp_aux :=
forall (val_a: Z) (val_b: Z) (rp: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (val_a_low: Z) (val_a_high: Z) (val_r_low: Z) (cy: Z)  (PreH1 : (rp = bp)) (PreH2 : (an > bn)) (PreH3 : (an >= bn)) (PreH4 : (bn >= 0)) (PreH5 : (an <= INT_MAX)) (PreH6 : (bn <= INT_MAX)) (PreH7 : ((an - bn ) > 0)) (PreH8 : (0 <= cy)) (PreH9 : (cy <= UINT_MAX)) (PreH10 : ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b ))) (PreH11 : (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) ))),
  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
|--
  “ ((rp + (bn * sizeof(UINT))) <> (ap + (bn * sizeof(UINT)))) ”
  &&  “ ((an - bn ) > 0) ”
  &&  “ (cy = cy) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ (rp = bp) ”
  &&  “ (an > bn) ”
  &&  “ (an >= bn) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ ((an - bn ) > 0) ”
  &&  “ (0 <= cy) ”
  &&  “ (cy <= UINT_MAX) ”
  &&  “ ((val_r_low - (cy * (Z.pow (UINT_MOD) (bn)) ) ) = (val_a_low - val_b )) ”
  &&  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
  **  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD rp val_r_low bn )
.

Definition mpn_sub_partial_solve_wit_10_rp_eq_bp := mpn_sub_partial_solve_wit_10_rp_eq_bp_pure -> mpn_sub_partial_solve_wit_10_rp_eq_bp_aux.

Definition mpn_sub_which_implies_wit_1 :=
(
forall (val_a: Z) (an: Z) (ap: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)) (PreH3 : (an <= INT_MAX)) (PreH4 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD ap val_a an )
|--
  EX (val_a_low: Z)  (val_a_high: Z) ,
  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
) \/
(
forall (val_a: Z) (an: Z) (ap: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)) (PreH3 : (an <= INT_MAX)) (PreH4 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD ap val_a an )
|--
  EX (val_a_low: Z)  (val_a_high: Z) ,
  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
).

Definition mpn_sub_which_implies_wit_2 :=
(
forall (val_a: Z) (an: Z) (ap: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)) (PreH3 : (an <= INT_MAX)) (PreH4 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD ap val_a an )
|--
  EX (val_a_low: Z)  (val_a_high: Z) ,
  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
) \/
(
forall (val_a: Z) (an: Z) (ap: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)) (PreH3 : (an <= INT_MAX)) (PreH4 : (bn <= INT_MAX)),
  (mpd_store_Z UINT_MOD ap val_a an )
|--
  EX (val_a_low: Z)  (val_a_high: Z) ,
  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
).

Definition mpn_sub_which_implies_wit_3 :=
(
forall (val_a: Z) (an: Z) (ap: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an > 0)) (PreH3 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a an )
|--
  EX (val_a_low: Z)  (val_a_high: Z) ,
  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
) \/
(
forall (val_a: Z) (an: Z) (ap: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an > 0)) (PreH3 : (bn >= 0)),
  (mpd_store_Z UINT_MOD ap val_a an )
|--
  EX (val_a_low: Z)  (val_a_high: Z) ,
  “ (val_a = (val_a_low + (val_a_high * (Z.pow (UINT_MOD) (bn)) ) )) ”
  &&  (mpd_store_Z UINT_MOD ap val_a_low bn )
  **  (mpd_store_Z UINT_MOD (ap + (bn * sizeof(UINT))) val_a_high (an - bn ) )
).

Definition mpn_sub_which_implies_wit_4 :=
(
forall (an: Z) (bn: Z) (rp: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)),
  (UIntArray.undef_full rp an )
|--
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
) \/
(
forall (an: Z) (bn: Z) (rp: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)),
  (UIntArray.undef_full rp an )
|--
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
).

Definition mpn_sub_which_implies_wit_4_split_goal_spatial :=
forall (an: Z) (bn: Z) (rp: Z)  (PreH1 : (an >= bn)) (PreH2 : (bn >= 0)),
  (UIntArray.undef_full rp an )
|--
  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_full (rp + (bn * sizeof(UINT))) (an - bn ) )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_sub_safety_wit_1_non_alias : mpn_sub_safety_wit_1_non_alias.
Axiom proof_of_mpn_sub_safety_wit_2_rp_eq_ap : mpn_sub_safety_wit_2_rp_eq_ap.
Axiom proof_of_mpn_sub_safety_wit_3_rp_eq_bp : mpn_sub_safety_wit_3_rp_eq_bp.
Axiom proof_of_mpn_sub_entail_wit_1_non_alias : mpn_sub_entail_wit_1_non_alias.
Axiom proof_of_mpn_sub_entail_wit_2_rp_eq_ap : mpn_sub_entail_wit_2_rp_eq_ap.
Axiom proof_of_mpn_sub_entail_wit_3_rp_eq_bp : mpn_sub_entail_wit_3_rp_eq_bp.
Axiom proof_of_mpn_sub_entail_wit_4_rp_eq_bp : mpn_sub_entail_wit_4_rp_eq_bp.
Axiom proof_of_mpn_sub_entail_wit_5_rp_eq_ap : mpn_sub_entail_wit_5_rp_eq_ap.
Axiom proof_of_mpn_sub_entail_wit_6_non_alias : mpn_sub_entail_wit_6_non_alias.
Axiom proof_of_mpn_sub_entail_wit_7_rp_eq_bp : mpn_sub_entail_wit_7_rp_eq_bp.
Axiom proof_of_mpn_sub_entail_wit_8_rp_eq_ap : mpn_sub_entail_wit_8_rp_eq_ap.
Axiom proof_of_mpn_sub_entail_wit_9_non_alias : mpn_sub_entail_wit_9_non_alias.
Axiom proof_of_mpn_sub_entail_wit_10_rp_eq_ap : mpn_sub_entail_wit_10_rp_eq_ap.
Axiom proof_of_mpn_sub_entail_wit_11_rp_eq_bp : mpn_sub_entail_wit_11_rp_eq_bp.
Axiom proof_of_mpn_sub_entail_wit_12_1_rp_eq_bp : mpn_sub_entail_wit_12_1_rp_eq_bp.
Axiom proof_of_mpn_sub_entail_wit_12_2_rp_eq_bp : mpn_sub_entail_wit_12_2_rp_eq_bp.
Axiom proof_of_mpn_sub_entail_wit_13_1_rp_eq_ap : mpn_sub_entail_wit_13_1_rp_eq_ap.
Axiom proof_of_mpn_sub_entail_wit_13_2_rp_eq_ap : mpn_sub_entail_wit_13_2_rp_eq_ap.
Axiom proof_of_mpn_sub_return_wit_1_non_alias : mpn_sub_return_wit_1_non_alias.
Axiom proof_of_mpn_sub_return_wit_2_rp_eq_ap : mpn_sub_return_wit_2_rp_eq_ap.
Axiom proof_of_mpn_sub_return_wit_3_rp_eq_bp : mpn_sub_return_wit_3_rp_eq_bp.
Axiom proof_of_mpn_sub_return_wit_4_non_alias : mpn_sub_return_wit_4_non_alias.
Axiom proof_of_mpn_sub_partial_solve_wit_1_rp_eq_ap : mpn_sub_partial_solve_wit_1_rp_eq_ap.
Axiom proof_of_mpn_sub_partial_solve_wit_2_rp_eq_bp : mpn_sub_partial_solve_wit_2_rp_eq_bp.
Axiom proof_of_mpn_sub_partial_solve_wit_3_non_alias : mpn_sub_partial_solve_wit_3_non_alias.
Axiom proof_of_mpn_sub_partial_solve_wit_4_non_alias : mpn_sub_partial_solve_wit_4_non_alias.
Axiom proof_of_mpn_sub_partial_solve_wit_5_non_alias : mpn_sub_partial_solve_wit_5_non_alias.
Axiom proof_of_mpn_sub_partial_solve_wit_6_rp_eq_ap : mpn_sub_partial_solve_wit_6_rp_eq_ap.
Axiom proof_of_mpn_sub_partial_solve_wit_7_rp_eq_bp : mpn_sub_partial_solve_wit_7_rp_eq_bp.
Axiom proof_of_mpn_sub_partial_solve_wit_8_non_alias_pure : mpn_sub_partial_solve_wit_8_non_alias_pure.
Axiom proof_of_mpn_sub_partial_solve_wit_8_non_alias : mpn_sub_partial_solve_wit_8_non_alias.
Axiom proof_of_mpn_sub_partial_solve_wit_9_rp_eq_ap : mpn_sub_partial_solve_wit_9_rp_eq_ap.
Axiom proof_of_mpn_sub_partial_solve_wit_10_rp_eq_bp_pure : mpn_sub_partial_solve_wit_10_rp_eq_bp_pure.
Axiom proof_of_mpn_sub_partial_solve_wit_10_rp_eq_bp : mpn_sub_partial_solve_wit_10_rp_eq_bp.
Axiom proof_of_mpn_sub_which_implies_wit_1 : mpn_sub_which_implies_wit_1.
Axiom proof_of_mpn_sub_which_implies_wit_2 : mpn_sub_which_implies_wit_2.
Axiom proof_of_mpn_sub_which_implies_wit_3 : mpn_sub_which_implies_wit_3.
Axiom proof_of_mpn_sub_which_implies_wit_4 : mpn_sub_which_implies_wit_4.

End VC_Correct.
