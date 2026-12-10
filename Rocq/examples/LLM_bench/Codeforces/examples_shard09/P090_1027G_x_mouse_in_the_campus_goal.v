From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([u64; u64], u64)%ctype :=
  fun F =>
HoareFun ([u64; u64], u64)%ctype
  (fun '((_ as m), (_ as x)) =>
  (“ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  (UInt64Array.undef_full ( &( "pr" ) ) 64 )
  **  (UInt64Array.undef_full ( &( "pe" ) ) 64 )
  **  ((( &( "nf" ) )) # Int  |->_)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)))
  (fun '((_ as m), (_ as x)) retval =>
  (EX (factor_count: Z)  (base: Z)  (accumulator: Z) ,
  “ (Spec m x retval ) ”
  &&  “ (0 <= factor_count) ”
  &&  “ (factor_count <= 64) ”
  &&  (UInt64Array.seg_shape ( &( "pr" ) ) 0 factor_count )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg_shape ( &( "pe" ) ) 0 factor_count )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> base)
  **  ((( &( "total_" ) )) # UInt64  |-> accumulator)))
  F.
End solver.
Module walk.
Definition default : naive_C_Rules.Spec ([i32; u64; u64; u64], void)%ctype :=
  fun F =>
ALL (m: Z),
ALL (x_value: Z),
ALL (factor_count: Z),
ALL (before: Z),
ALL (pr_values: (@list Z)),
ALL (pe_values: (@list Z)),
HoareFun ([i32; u64; u64; u64], void)%ctype
  (fun '((_ as i), ((_ as d), ((_ as phi), (_ as ord)))) =>
  (“ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= factor_count) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> before)))
  (fun '((_ as i), ((_ as d), ((_ as phi), (_ as ord)))) (_ : unit) =>
  ((UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) ))))
  F.
End walk.
Module order.
Definition default : naive_C_Rules.Spec ([u64; u64; u64], u64)%ctype :=
  fun F =>
ALL (x0: Z),
ALL (modulus0: Z),
ALL (phi0: Z),
HoareFun ([u64; u64; u64], u64)%ctype
  (fun '((_ as x), ((_ as modulus), (_ as phi))) =>
  (“ (x = x0) ”
  &&  “ (modulus = modulus0) ”
  &&  “ (phi = phi0) ”
  &&  “ (modulus0 <= 100000000000000) ”
  &&  “ (OrderInput x0 modulus0 phi0 ) ”
  &&  emp))
  (fun '((_ as x), ((_ as modulus), (_ as phi))) retval =>
  (“ (OrderResult x0 modulus0 retval ) ”
  &&  emp))
  F.
End order.
Module gcd_.
Definition default : naive_C_Rules.Spec ([u64; u64], u64)%ctype :=
  fun F =>
ALL (a0: Z),
ALL (b0: Z),
HoareFun ([u64; u64], u64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ (a = a0) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= a0) ”
  &&  “ (a0 <= 100000000000000) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= 100000000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (Zgcd (a0) (b0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= (a0 + b0 )) ”
  &&  emp))
  F.
End gcd_.
Module powmod.
Definition default : naive_C_Rules.Spec ([u64; u64; u64], u64)%ctype :=
  fun F =>
ALL (base: Z),
ALL (exponent: Z),
ALL (modulus0: Z),
HoareFun ([u64; u64; u64], u64)%ctype
  (fun '((_ as b), ((_ as e), (_ as modulus))) =>
  (“ (b = base) ”
  &&  “ (e = exponent) ”
  &&  “ (modulus = modulus0) ”
  &&  “ (1 <= modulus0) ”
  &&  “ (modulus0 <= 100000000000000) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= UINT64_MAX) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= 100000000000000) ”
  &&  emp))
  (fun '((_ as b), ((_ as e), (_ as modulus))) retval =>
  (“ (retval = ((base^exponent) % ( modulus0 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < modulus0) ”
  &&  emp))
  F.
End powmod.
Module mulmod.
Definition default : naive_C_Rules.Spec ([u64; u64; u64], u64)%ctype :=
  fun F =>
ALL (a0: Z),
ALL (b0: Z),
ALL (modulus0: Z),
HoareFun ([u64; u64; u64], u64)%ctype
  (fun '((_ as a), ((_ as b), (_ as modulus))) =>
  (“ (a = a0) ”
  &&  “ (b = b0) ”
  &&  “ (modulus = modulus0) ”
  &&  “ (1 <= modulus0) ”
  &&  “ (modulus0 <= 100000000000000) ”
  &&  “ (0 <= a0) ”
  &&  “ (a0 <= UINT64_MAX) ”
  &&  “ (0 <= b0) ”
  &&  “ (b0 <= UINT64_MAX) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as modulus))) retval =>
  (“ (retval = ((a0 * b0 ) % ( modulus0 ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < modulus0) ”
  &&  emp))
  F.
End mulmod.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module walk.
Definition default : Assertion :=
  func_ptr_spec ( &( "walk" ) ) Specs.walk.default.
End walk.
Module order.
Definition default : Assertion :=
  func_ptr_spec ( &( "order" ) ) Specs.order.default.
End order.
Module gcd_.
Definition default : Assertion :=
  func_ptr_spec ( &( "gcd_" ) ) Specs.gcd_.default.
End gcd_.
Module powmod.
Definition default : Assertion :=
  func_ptr_spec ( &( "powmod" ) ) Specs.powmod.default.
End powmod.
Module mulmod.
Definition default : Assertion :=
  func_ptr_spec ( &( "mulmod" ) ) Specs.mulmod.default.
End mulmod.
End FnPtrSpec.

(*----- Function mulmod -----*)

Definition mulmod_safety_wit_1 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= a0)) (PreH7 : (a0 <= UINT64_MAX)) (PreH8 : (0 <= b0)) (PreH9 : (b0 <= UINT64_MAX)),
  ((( &( "r" ) )) # UInt64  |->_)
  **  ((( &( "a" ) )) # UInt64  |-> a)
  **  ((( &( "b" ) )) # UInt64  |-> b)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mulmod_safety_wit_2 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= a0)) (PreH7 : (a0 <= UINT64_MAX)) (PreH8 : (0 <= b0)) (PreH9 : (b0 <= UINT64_MAX)),
  ((( &( "r" ) )) # UInt64  |-> 0)
  **  ((( &( "a" ) )) # UInt64  |-> a)
  **  ((( &( "b" ) )) # UInt64  |-> b)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
|--
  “ (modulus <> 0) ”
.

Definition mulmod_safety_wit_3 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= a0)) (PreH7 : (a0 <= UINT64_MAX)) (PreH8 : (0 <= b0)) (PreH9 : (b0 <= UINT64_MAX)),
  ((( &( "r" ) )) # UInt64  |-> 0)
  **  ((( &( "a" ) )) # UInt64  |-> (a % ( modulus ) ))
  **  ((( &( "b" ) )) # UInt64  |-> b)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
|--
  “ (modulus <> 0) ”
.

Definition mulmod_safety_wit_4 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= a)) (PreH7 : (0 <= b)) (PreH8 : (0 <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r )) (PreH15 : (b_2 <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> a_2)
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mulmod_safety_wit_5 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((r + a_2 ) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> a_2)
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> ((r + a_2 ) - modulus ))
|--
  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition mulmod_safety_wit_6 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((r + a_2 ) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> a_2)
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> ((r + a_2 ) - modulus ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mulmod_safety_wit_7 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((r + a_2 ) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> a_2)
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> (r + a_2 ))
|--
  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition mulmod_safety_wit_8 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((r + a_2 ) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> a_2)
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> (r + a_2 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mulmod_safety_wit_9 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= a)) (PreH7 : (0 <= b)) (PreH8 : (0 <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r )) (PreH15 : (b_2 <> 0)) (PreH16 : ((Z.land b_2 1) = 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> a_2)
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> r)
|--
  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition mulmod_safety_wit_10 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= a)) (PreH7 : (0 <= b)) (PreH8 : (0 <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r )) (PreH15 : (b_2 <> 0)) (PreH16 : ((Z.land b_2 1) = 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> a_2)
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mulmod_safety_wit_11 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> ((r + a_2 ) - modulus ))
|--
  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition mulmod_safety_wit_12 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> ((r + a_2 ) - modulus ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mulmod_safety_wit_13 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> (r + a_2 ))
|--
  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition mulmod_safety_wit_14 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> (r + a_2 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mulmod_safety_wit_15 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> r)
|--
  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition mulmod_safety_wit_16 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mulmod_safety_wit_17 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> ((r + a_2 ) - modulus ))
|--
  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition mulmod_safety_wit_18 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> ((r + a_2 ) - modulus ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mulmod_safety_wit_19 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> (r + a_2 ))
|--
  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition mulmod_safety_wit_20 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> (r + a_2 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mulmod_safety_wit_21 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> r)
|--
  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition mulmod_safety_wit_22 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "a" ) )) # UInt64  |-> (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "r" ) )) # UInt64  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mulmod_entail_wit_1 :=
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= a0)) (PreH7 : (a0 <= UINT64_MAX)) (PreH8 : (0 <= b0)) (PreH9 : (b0 <= UINT64_MAX)),
  TT && emp 
|--
  “ (a0 = a) ”
  &&  “ (b0 = b) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= a) ”
  &&  “ (0 <= b) ”
  &&  “ (0 <= (a % ( modulus ) )) ”
  &&  “ ((a % ( modulus ) ) < modulus) ”
  &&  “ (0 <= (b % ( modulus ) )) ”
  &&  “ ((b % ( modulus ) ) < modulus) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < modulus) ”
  &&  “ (MulLoopState a b modulus (a % ( modulus ) ) (b % ( modulus ) ) 0 ) ”
  &&  emp
) \/
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= a0)) (PreH7 : (a0 <= UINT64_MAX)) (PreH8 : (0 <= b0)) (PreH9 : (b0 <= UINT64_MAX)),
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 (a0 % ( modulus0 ) ) (b0 % ( modulus0 ) ) 0 ) ”
  &&  “ ((b0 % ( modulus0 ) ) < modulus0) ”
  &&  “ (0 <= (b0 % ( modulus0 ) )) ”
  &&  “ ((a0 % ( modulus0 ) ) < modulus0) ”
  &&  “ (0 <= (a0 % ( modulus0 ) )) ”
  &&  emp
).

Definition mulmod_entail_wit_1_split_goal_1 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= a0)) (PreH7 : (a0 <= UINT64_MAX)) (PreH8 : (0 <= b0)) (PreH9 : (b0 <= UINT64_MAX)),
  (MulLoopState a0 b0 modulus0 (a0 % ( modulus0 ) ) (b0 % ( modulus0 ) ) 0 )
.

Definition mulmod_entail_wit_1_split_goal_2 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= a0)) (PreH7 : (a0 <= UINT64_MAX)) (PreH8 : (0 <= b0)) (PreH9 : (b0 <= UINT64_MAX)),
  ((b0 % ( modulus0 ) ) < modulus0)
.

Definition mulmod_entail_wit_1_split_goal_3 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= a0)) (PreH7 : (a0 <= UINT64_MAX)) (PreH8 : (0 <= b0)) (PreH9 : (b0 <= UINT64_MAX)),
  (0 <= (b0 % ( modulus0 ) ))
.

Definition mulmod_entail_wit_1_split_goal_4 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= a0)) (PreH7 : (a0 <= UINT64_MAX)) (PreH8 : (0 <= b0)) (PreH9 : (b0 <= UINT64_MAX)),
  ((a0 % ( modulus0 ) ) < modulus0)
.

Definition mulmod_entail_wit_1_split_goal_5 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= a0)) (PreH7 : (a0 <= UINT64_MAX)) (PreH8 : (0 <= b0)) (PreH9 : (b0 <= UINT64_MAX)),
  (0 <= (a0 % ( modulus0 ) ))
.

Definition mulmod_entail_wit_2_1 :=
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  TT && emp 
|--
  “ (a0 = a) ”
  &&  “ (b0 = b) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= a) ”
  &&  “ (0 <= b) ”
  &&  “ (0 <= ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus )) ”
  &&  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ) < modulus) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ ((Z.shiftr b_2 1) < modulus) ”
  &&  “ (0 <= ((r + a_2 ) - modulus )) ”
  &&  “ (((r + a_2 ) - modulus ) < modulus) ”
  &&  “ (MulLoopState a b modulus ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ) (Z.shiftr b_2 1) ((r + a_2 ) - modulus ) ) ”
  &&  emp
) \/
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) (Z.shiftr b_2 1) ((r + a_2 ) - modulus0 ) ) ”
  &&  “ ((Z.shiftr b_2 1) < modulus0) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) < modulus0) ”
  &&  emp
).

Definition mulmod_entail_wit_2_1_split_goal_1 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) (Z.shiftr b_2 1) ((r + a_2 ) - modulus0 ) )
.

Definition mulmod_entail_wit_2_1_split_goal_2 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((Z.shiftr b_2 1) < modulus0)
.

Definition mulmod_entail_wit_2_1_split_goal_3 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (0 <= (Z.shiftr b_2 1))
.

Definition mulmod_entail_wit_2_1_split_goal_4 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) < modulus0)
.

Definition mulmod_entail_wit_2_2 :=
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  TT && emp 
|--
  “ (a0 = a) ”
  &&  “ (b0 = b) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= a) ”
  &&  “ (0 <= b) ”
  &&  “ (0 <= ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus )) ”
  &&  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ) < modulus) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ ((Z.shiftr b_2 1) < modulus) ”
  &&  “ (0 <= (r + a_2 )) ”
  &&  “ ((r + a_2 ) < modulus) ”
  &&  “ (MulLoopState a b modulus ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ) (Z.shiftr b_2 1) (r + a_2 ) ) ”
  &&  emp
) \/
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) (Z.shiftr b_2 1) (r + a_2 ) ) ”
  &&  “ ((Z.shiftr b_2 1) < modulus0) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) < modulus0) ”
  &&  emp
).

Definition mulmod_entail_wit_2_2_split_goal_1 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) (Z.shiftr b_2 1) (r + a_2 ) )
.

Definition mulmod_entail_wit_2_2_split_goal_2 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((Z.shiftr b_2 1) < modulus0)
.

Definition mulmod_entail_wit_2_2_split_goal_3 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (0 <= (Z.shiftr b_2 1))
.

Definition mulmod_entail_wit_2_2_split_goal_4 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) < modulus0)
.

Definition mulmod_entail_wit_2_3 :=
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  TT && emp 
|--
  “ (a0 = a) ”
  &&  “ (b0 = b) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= a) ”
  &&  “ (0 <= b) ”
  &&  “ (0 <= ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus )) ”
  &&  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ) < modulus) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ ((Z.shiftr b_2 1) < modulus) ”
  &&  “ (0 <= r) ”
  &&  “ (r < modulus) ”
  &&  “ (MulLoopState a b modulus ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus ) (Z.shiftr b_2 1) r ) ”
  &&  emp
) \/
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) (Z.shiftr b_2 1) r ) ”
  &&  “ ((Z.shiftr b_2 1) < modulus0) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) < modulus0) ”
  &&  emp
).

Definition mulmod_entail_wit_2_3_split_goal_1 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  (MulLoopState a0 b0 modulus0 ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) (Z.shiftr b_2 1) r )
.

Definition mulmod_entail_wit_2_3_split_goal_2 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  ((Z.shiftr b_2 1) < modulus0)
.

Definition mulmod_entail_wit_2_3_split_goal_3 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  (0 <= (Z.shiftr b_2 1))
.

Definition mulmod_entail_wit_2_3_split_goal_4 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) >= modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  (((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) - modulus0 ) < modulus0)
.

Definition mulmod_entail_wit_2_4 :=
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  TT && emp 
|--
  “ (a0 = a) ”
  &&  “ (b0 = b) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= a) ”
  &&  “ (0 <= b) ”
  &&  “ (0 <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ ((Z.shiftr b_2 1) < modulus) ”
  &&  “ (0 <= ((r + a_2 ) - modulus )) ”
  &&  “ (((r + a_2 ) - modulus ) < modulus) ”
  &&  “ (MulLoopState a b modulus (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) ((r + a_2 ) - modulus ) ) ”
  &&  emp
) \/
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) ((r + a_2 ) - modulus0 ) ) ”
  &&  “ ((Z.shiftr b_2 1) < modulus0) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ (0 <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ”
  &&  emp
).

Definition mulmod_entail_wit_2_4_split_goal_1 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) ((r + a_2 ) - modulus0 ) )
.

Definition mulmod_entail_wit_2_4_split_goal_2 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((Z.shiftr b_2 1) < modulus0)
.

Definition mulmod_entail_wit_2_4_split_goal_3 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (0 <= (Z.shiftr b_2 1))
.

Definition mulmod_entail_wit_2_4_split_goal_4 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) >= modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (0 <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))
.

Definition mulmod_entail_wit_2_5 :=
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  TT && emp 
|--
  “ (a0 = a) ”
  &&  “ (b0 = b) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= a) ”
  &&  “ (0 <= b) ”
  &&  “ (0 <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ ((Z.shiftr b_2 1) < modulus) ”
  &&  “ (0 <= (r + a_2 )) ”
  &&  “ ((r + a_2 ) < modulus) ”
  &&  “ (MulLoopState a b modulus (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) (r + a_2 ) ) ”
  &&  emp
) \/
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) (r + a_2 ) ) ”
  &&  “ ((Z.shiftr b_2 1) < modulus0) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ (0 <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ”
  &&  emp
).

Definition mulmod_entail_wit_2_5_split_goal_1 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) (r + a_2 ) )
.

Definition mulmod_entail_wit_2_5_split_goal_2 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  ((Z.shiftr b_2 1) < modulus0)
.

Definition mulmod_entail_wit_2_5_split_goal_3 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (0 <= (Z.shiftr b_2 1))
.

Definition mulmod_entail_wit_2_5_split_goal_4 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : ((r + a_2 ) < modulus)) (PreH3 : (a0 = a)) (PreH4 : (b0 = b)) (PreH5 : (modulus0 = modulus)) (PreH6 : (1 <= modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (0 <= a)) (PreH9 : (0 <= b)) (PreH10 : (0 <= a_2)) (PreH11 : (a_2 < modulus)) (PreH12 : (0 <= b_2)) (PreH13 : (b_2 < modulus)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (MulLoopState a b modulus a_2 b_2 r )) (PreH17 : (b_2 <> 0)) (PreH18 : ((Z.land b_2 1) <> 0)),
  (0 <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))
.

Definition mulmod_entail_wit_2_6 :=
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  TT && emp 
|--
  “ (a0 = a) ”
  &&  “ (b0 = b) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= a) ”
  &&  “ (0 <= b) ”
  &&  “ (0 <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ ((Z.shiftr b_2 1) < modulus) ”
  &&  “ (0 <= r) ”
  &&  “ (r < modulus) ”
  &&  “ (MulLoopState a b modulus (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) r ) ”
  &&  emp
) \/
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  TT && emp 
|--
  “ (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) r ) ”
  &&  “ ((Z.shiftr b_2 1) < modulus0) ”
  &&  “ (0 <= (Z.shiftr b_2 1)) ”
  &&  “ (0 <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64))) ”
  &&  emp
).

Definition mulmod_entail_wit_2_6_split_goal_1 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  (MulLoopState a0 b0 modulus0 (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) (Z.shiftr b_2 1) r )
.

Definition mulmod_entail_wit_2_6_split_goal_2 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  ((Z.shiftr b_2 1) < modulus0)
.

Definition mulmod_entail_wit_2_6_split_goal_3 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  (0 <= (Z.shiftr b_2 1))
.

Definition mulmod_entail_wit_2_6_split_goal_4 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl a_2 1)) (64)) < modulus)) (PreH2 : (a0 = a)) (PreH3 : (b0 = b)) (PreH4 : (modulus0 = modulus)) (PreH5 : (1 <= modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (0 <= a)) (PreH8 : (0 <= b)) (PreH9 : (0 <= a_2)) (PreH10 : (a_2 < modulus)) (PreH11 : (0 <= b_2)) (PreH12 : (b_2 < modulus)) (PreH13 : (0 <= r)) (PreH14 : (r < modulus)) (PreH15 : (MulLoopState a b modulus a_2 b_2 r )) (PreH16 : (b_2 <> 0)) (PreH17 : ((Z.land b_2 1) = 0)),
  (0 <= (unsigned_last_nbits ((Z.shiftl a_2 1)) (64)))
.

Definition mulmod_return_wit_1 :=
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= a)) (PreH7 : (0 <= b)) (PreH8 : (0 <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r )) (PreH15 : (b_2 = 0)),
  TT && emp 
|--
  “ (r = ((a0 * b0 ) % ( modulus0 ) )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < modulus0) ”
  &&  emp
) \/
(
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= a)) (PreH7 : (0 <= b)) (PreH8 : (0 <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r )) (PreH15 : (b_2 = 0)),
  TT && emp 
|--
  “ (r = ((a0 * b0 ) % ( modulus0 ) )) ”
  &&  emp
).

Definition mulmod_return_wit_1_split_goal_1 :=
forall (a0: Z) (b0: Z) (modulus0: Z) (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (r: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= a)) (PreH7 : (0 <= b)) (PreH8 : (0 <= a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= r)) (PreH13 : (r < modulus)) (PreH14 : (MulLoopState a b modulus a_2 b_2 r )) (PreH15 : (b_2 = 0)),
  (r = ((a0 * b0 ) % ( modulus0 ) ))
.

(*----- Function powmod -----*)

Definition powmod_safety_wit_1 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z)  (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (base <= UINT64_MAX)) (PreH8 : (0 <= exponent)) (PreH9 : (exponent <= 100000000000000)),
  ((( &( "r" ) )) # UInt64  |->_)
  **  ((( &( "b" ) )) # UInt64  |-> b)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
|--
  “ (modulus <> 0) ”
.

Definition powmod_safety_wit_2 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z)  (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (base <= UINT64_MAX)) (PreH8 : (0 <= exponent)) (PreH9 : (exponent <= 100000000000000)),
  ((( &( "r" ) )) # UInt64  |->_)
  **  ((( &( "b" ) )) # UInt64  |-> b)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition powmod_safety_wit_3 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z)  (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (base <= UINT64_MAX)) (PreH8 : (0 <= exponent)) (PreH9 : (exponent <= 100000000000000)),
  ((( &( "r" ) )) # UInt64  |-> (1 % ( modulus ) ))
  **  ((( &( "b" ) )) # UInt64  |-> b)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
|--
  “ (modulus <> 0) ”
.

Definition powmod_safety_wit_4 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z)  (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : (0 <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH14 : (e_2 <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
  **  ((( &( "e" ) )) # UInt64  |-> e_2)
  **  ((( &( "r" ) )) # UInt64  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition powmod_safety_wit_5 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = ((r * b_2 ) % ( modulus ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : (0 <= base)) (PreH13 : (0 <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : (0 <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : (0 <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH20 : (e_2 <> 0)) (PreH21 : ((Z.land e_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "b" ) )) # UInt64  |-> retval_2)
  **  ((( &( "e" ) )) # UInt64  |-> e_2)
  **  ((( &( "r" ) )) # UInt64  |-> retval)
|--
  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition powmod_safety_wit_6 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = ((r * b_2 ) % ( modulus ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : (0 <= base)) (PreH13 : (0 <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : (0 <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : (0 <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH20 : (e_2 <> 0)) (PreH21 : ((Z.land e_2 1) <> 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "b" ) )) # UInt64  |-> retval_2)
  **  ((( &( "e" ) )) # UInt64  |-> e_2)
  **  ((( &( "r" ) )) # UInt64  |-> retval)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition powmod_safety_wit_7 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z)  (PreH1 : (retval = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : (0 <= base)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH17 : (e_2 <> 0)) (PreH18 : ((Z.land e_2 1) = 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "b" ) )) # UInt64  |-> retval)
  **  ((( &( "e" ) )) # UInt64  |-> e_2)
  **  ((( &( "r" ) )) # UInt64  |-> r)
|--
  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition powmod_safety_wit_8 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z)  (PreH1 : (retval = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : (0 <= base)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH17 : (e_2 <> 0)) (PreH18 : ((Z.land e_2 1) = 0)),
  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "b" ) )) # UInt64  |-> retval)
  **  ((( &( "e" ) )) # UInt64  |-> e_2)
  **  ((( &( "r" ) )) # UInt64  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition powmod_entail_wit_1 :=
(
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z)  (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (base <= UINT64_MAX)) (PreH8 : (0 <= exponent)) (PreH9 : (exponent <= 100000000000000)),
  TT && emp 
|--
  “ (base = b) ”
  &&  “ (exponent = e) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= base) ”
  &&  “ (0 <= (b % ( modulus ) )) ”
  &&  “ ((b % ( modulus ) ) < modulus) ”
  &&  “ (0 <= e) ”
  &&  “ (e <= exponent) ”
  &&  “ (0 <= (1 % ( modulus ) )) ”
  &&  “ ((1 % ( modulus ) ) < modulus) ”
  &&  “ (PowLoopState base exponent modulus (b % ( modulus ) ) e (1 % ( modulus ) ) ) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z)  (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (base <= UINT64_MAX)) (PreH8 : (0 <= exponent)) (PreH9 : (exponent <= 100000000000000)),
  TT && emp 
|--
  “ (PowLoopState base exponent modulus0 (base % ( modulus0 ) ) exponent (1 % ( modulus0 ) ) ) ”
  &&  “ ((1 % ( modulus0 ) ) < modulus0) ”
  &&  “ (0 <= (1 % ( modulus0 ) )) ”
  &&  “ ((base % ( modulus0 ) ) < modulus0) ”
  &&  “ (0 <= (base % ( modulus0 ) )) ”
  &&  emp
).

Definition powmod_entail_wit_1_split_goal_1 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z)  (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (base <= UINT64_MAX)) (PreH8 : (0 <= exponent)) (PreH9 : (exponent <= 100000000000000)),
  (PowLoopState base exponent modulus0 (base % ( modulus0 ) ) exponent (1 % ( modulus0 ) ) )
.

Definition powmod_entail_wit_1_split_goal_2 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z)  (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (base <= UINT64_MAX)) (PreH8 : (0 <= exponent)) (PreH9 : (exponent <= 100000000000000)),
  ((1 % ( modulus0 ) ) < modulus0)
.

Definition powmod_entail_wit_1_split_goal_3 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z)  (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (base <= UINT64_MAX)) (PreH8 : (0 <= exponent)) (PreH9 : (exponent <= 100000000000000)),
  (0 <= (1 % ( modulus0 ) ))
.

Definition powmod_entail_wit_1_split_goal_4 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z)  (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (base <= UINT64_MAX)) (PreH8 : (0 <= exponent)) (PreH9 : (exponent <= 100000000000000)),
  ((base % ( modulus0 ) ) < modulus0)
.

Definition powmod_entail_wit_1_split_goal_5 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z)  (PreH1 : (b = base)) (PreH2 : (e = exponent)) (PreH3 : (modulus = modulus0)) (PreH4 : (1 <= modulus0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (base <= UINT64_MAX)) (PreH8 : (0 <= exponent)) (PreH9 : (exponent <= 100000000000000)),
  (0 <= (base % ( modulus0 ) ))
.

Definition powmod_entail_wit_2_1 :=
(
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = ((r * b_2 ) % ( modulus ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : (0 <= base)) (PreH13 : (0 <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : (0 <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : (0 <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH20 : (e_2 <> 0)) (PreH21 : ((Z.land e_2 1) <> 0)),
  TT && emp 
|--
  “ (base = b) ”
  &&  “ (exponent = e) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= base) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < modulus) ”
  &&  “ (0 <= (Z.shiftr e_2 1)) ”
  &&  “ ((Z.shiftr e_2 1) <= exponent) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < modulus) ”
  &&  “ (PowLoopState base exponent modulus retval_2 (Z.shiftr e_2 1) retval ) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = ((r * b_2 ) % ( modulus ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : (0 <= base)) (PreH13 : (0 <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : (0 <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : (0 <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH20 : (e_2 <> 0)) (PreH21 : ((Z.land e_2 1) <> 0)),
  TT && emp 
|--
  “ (PowLoopState base exponent modulus0 ((b_2 * b_2 ) % ( modulus0 ) ) (Z.shiftr e_2 1) ((r * b_2 ) % ( modulus0 ) ) ) ”
  &&  “ ((Z.shiftr e_2 1) <= exponent) ”
  &&  “ (0 <= (Z.shiftr e_2 1)) ”
  &&  emp
).

Definition powmod_entail_wit_2_1_split_goal_1 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = ((r * b_2 ) % ( modulus ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : (0 <= base)) (PreH13 : (0 <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : (0 <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : (0 <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH20 : (e_2 <> 0)) (PreH21 : ((Z.land e_2 1) <> 0)),
  (PowLoopState base exponent modulus0 ((b_2 * b_2 ) % ( modulus0 ) ) (Z.shiftr e_2 1) ((r * b_2 ) % ( modulus0 ) ) )
.

Definition powmod_entail_wit_2_1_split_goal_2 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = ((r * b_2 ) % ( modulus ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : (0 <= base)) (PreH13 : (0 <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : (0 <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : (0 <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH20 : (e_2 <> 0)) (PreH21 : ((Z.land e_2 1) <> 0)),
  ((Z.shiftr e_2 1) <= exponent)
.

Definition powmod_entail_wit_2_1_split_goal_3 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < modulus)) (PreH4 : (retval = ((r * b_2 ) % ( modulus ) ))) (PreH5 : (0 <= retval)) (PreH6 : (retval < modulus)) (PreH7 : (base = b)) (PreH8 : (exponent = e)) (PreH9 : (modulus0 = modulus)) (PreH10 : (1 <= modulus)) (PreH11 : (modulus <= 100000000000000)) (PreH12 : (0 <= base)) (PreH13 : (0 <= b_2)) (PreH14 : (b_2 < modulus)) (PreH15 : (0 <= e_2)) (PreH16 : (e_2 <= exponent)) (PreH17 : (0 <= r)) (PreH18 : (r < modulus)) (PreH19 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH20 : (e_2 <> 0)) (PreH21 : ((Z.land e_2 1) <> 0)),
  (0 <= (Z.shiftr e_2 1))
.

Definition powmod_entail_wit_2_2 :=
(
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z)  (PreH1 : (retval = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : (0 <= base)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH17 : (e_2 <> 0)) (PreH18 : ((Z.land e_2 1) = 0)),
  TT && emp 
|--
  “ (base = b) ”
  &&  “ (exponent = e) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= base) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < modulus) ”
  &&  “ (0 <= (Z.shiftr e_2 1)) ”
  &&  “ ((Z.shiftr e_2 1) <= exponent) ”
  &&  “ (0 <= r) ”
  &&  “ (r < modulus) ”
  &&  “ (PowLoopState base exponent modulus retval (Z.shiftr e_2 1) r ) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z)  (PreH1 : (retval = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : (0 <= base)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH17 : (e_2 <> 0)) (PreH18 : ((Z.land e_2 1) = 0)),
  TT && emp 
|--
  “ (PowLoopState base exponent modulus0 ((b_2 * b_2 ) % ( modulus0 ) ) (Z.shiftr e_2 1) r ) ”
  &&  “ ((Z.shiftr e_2 1) <= exponent) ”
  &&  “ (0 <= (Z.shiftr e_2 1)) ”
  &&  emp
).

Definition powmod_entail_wit_2_2_split_goal_1 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z)  (PreH1 : (retval = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : (0 <= base)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH17 : (e_2 <> 0)) (PreH18 : ((Z.land e_2 1) = 0)),
  (PowLoopState base exponent modulus0 ((b_2 * b_2 ) % ( modulus0 ) ) (Z.shiftr e_2 1) r )
.

Definition powmod_entail_wit_2_2_split_goal_2 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z)  (PreH1 : (retval = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : (0 <= base)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH17 : (e_2 <> 0)) (PreH18 : ((Z.land e_2 1) = 0)),
  ((Z.shiftr e_2 1) <= exponent)
.

Definition powmod_entail_wit_2_2_split_goal_3 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z)  (PreH1 : (retval = ((b_2 * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : (0 <= base)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH17 : (e_2 <> 0)) (PreH18 : ((Z.land e_2 1) = 0)),
  (0 <= (Z.shiftr e_2 1))
.

Definition powmod_return_wit_1 :=
(
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z)  (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : (0 <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH14 : (e_2 = 0)),
  TT && emp 
|--
  “ (r = ((base^exponent) % ( modulus0 ) )) ”
  &&  “ (0 <= r) ”
  &&  “ (r < modulus0) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z)  (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : (0 <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH14 : (e_2 = 0)),
  TT && emp 
|--
  “ (r = ((base^exponent) % ( modulus0 ) )) ”
  &&  emp
).

Definition powmod_return_wit_1_split_goal_1 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z)  (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : (0 <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH14 : (e_2 = 0)),
  (r = ((base^exponent) % ( modulus0 ) ))
.

Definition powmod_partial_solve_wit_1 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z)  (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : (0 <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH14 : (e_2 <> 0)) (PreH15 : ((Z.land e_2 1) <> 0)),
  TT && emp 
|--
  “ (r = r) ”
  &&  “ (b_2 = b_2) ”
  &&  “ (modulus = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= r) ”
  &&  “ (r <= UINT64_MAX) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 <= UINT64_MAX) ”
  &&  “ (base = b) ”
  &&  “ (exponent = e) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= base) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 < modulus) ”
  &&  “ (0 <= e_2) ”
  &&  “ (e_2 <= exponent) ”
  &&  “ (0 <= r) ”
  &&  “ (r < modulus) ”
  &&  “ (PowLoopState base exponent modulus b_2 e_2 r ) ”
  &&  “ (e_2 <> 0) ”
  &&  “ ((Z.land e_2 1) <> 0) ”
  &&  emp
.

Definition powmod_partial_solve_wit_2 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z) (retval: Z)  (PreH1 : (retval = ((r * b_2 ) % ( modulus ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < modulus)) (PreH4 : (base = b)) (PreH5 : (exponent = e)) (PreH6 : (modulus0 = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 100000000000000)) (PreH9 : (0 <= base)) (PreH10 : (0 <= b_2)) (PreH11 : (b_2 < modulus)) (PreH12 : (0 <= e_2)) (PreH13 : (e_2 <= exponent)) (PreH14 : (0 <= r)) (PreH15 : (r < modulus)) (PreH16 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH17 : (e_2 <> 0)) (PreH18 : ((Z.land e_2 1) <> 0)),
  TT && emp 
|--
  “ (b_2 = b_2) ”
  &&  “ (b_2 = b_2) ”
  &&  “ (modulus = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 <= UINT64_MAX) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 <= UINT64_MAX) ”
  &&  “ (retval = ((r * b_2 ) % ( modulus ) )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < modulus) ”
  &&  “ (base = b) ”
  &&  “ (exponent = e) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= base) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 < modulus) ”
  &&  “ (0 <= e_2) ”
  &&  “ (e_2 <= exponent) ”
  &&  “ (0 <= r) ”
  &&  “ (r < modulus) ”
  &&  “ (PowLoopState base exponent modulus b_2 e_2 r ) ”
  &&  “ (e_2 <> 0) ”
  &&  “ ((Z.land e_2 1) <> 0) ”
  &&  emp
.

Definition powmod_partial_solve_wit_3 :=
forall (base: Z) (exponent: Z) (modulus0: Z) (b: Z) (e: Z) (modulus: Z) (b_2: Z) (e_2: Z) (r: Z)  (PreH1 : (base = b)) (PreH2 : (exponent = e)) (PreH3 : (modulus0 = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (0 <= base)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 < modulus)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= exponent)) (PreH11 : (0 <= r)) (PreH12 : (r < modulus)) (PreH13 : (PowLoopState base exponent modulus b_2 e_2 r )) (PreH14 : (e_2 <> 0)) (PreH15 : ((Z.land e_2 1) = 0)),
  TT && emp 
|--
  “ (b_2 = b_2) ”
  &&  “ (b_2 = b_2) ”
  &&  “ (modulus = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 <= UINT64_MAX) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 <= UINT64_MAX) ”
  &&  “ (base = b) ”
  &&  “ (exponent = e) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= base) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 < modulus) ”
  &&  “ (0 <= e_2) ”
  &&  “ (e_2 <= exponent) ”
  &&  “ (0 <= r) ”
  &&  “ (r < modulus) ”
  &&  “ (PowLoopState base exponent modulus b_2 e_2 r ) ”
  &&  “ (e_2 <> 0) ”
  &&  “ ((Z.land e_2 1) = 0) ”
  &&  emp
.

(*----- Function gcd_ -----*)

Definition gcd__safety_wit_1 :=
forall (a0: Z) (b0: Z) (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (0 <= a0)) (PreH4 : (0 <= b0)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2 )) (PreH10 : (b_2 <> 0)),
  ((( &( "t" ) )) # UInt64  |->_)
  **  ((( &( "a" ) )) # UInt64  |-> a_2)
  **  ((( &( "b" ) )) # UInt64  |-> b_2)
|--
  “ (b_2 <> 0) ”
.

Definition gcd__entail_wit_1 :=
(
forall (a0: Z) (b0: Z) (a: Z) (b: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (0 <= a0)) (PreH4 : (a0 <= 100000000000000)) (PreH5 : (0 <= b0)) (PreH6 : (b0 <= 100000000000000)),
  TT && emp 
|--
  “ (a0 = a) ”
  &&  “ (b0 = b) ”
  &&  “ (0 <= a0) ”
  &&  “ (0 <= b0) ”
  &&  “ (0 <= a) ”
  &&  “ (a <= 100000000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 100000000000000) ”
  &&  “ (GcdLoopState a0 b0 a b ) ”
  &&  emp
) \/
(
forall (a0: Z) (b0: Z) (a: Z) (b: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (0 <= a0)) (PreH4 : (a0 <= 100000000000000)) (PreH5 : (0 <= b0)) (PreH6 : (b0 <= 100000000000000)),
  TT && emp 
|--
  “ (GcdLoopState a0 b0 a0 b0 ) ”
  &&  emp
).

Definition gcd__entail_wit_1_split_goal_1 :=
forall (a0: Z) (b0: Z) (a: Z) (b: Z)  (PreH1 : (a = a0)) (PreH2 : (b = b0)) (PreH3 : (0 <= a0)) (PreH4 : (a0 <= 100000000000000)) (PreH5 : (0 <= b0)) (PreH6 : (b0 <= 100000000000000)),
  (GcdLoopState a0 b0 a0 b0 )
.

Definition gcd__entail_wit_2 :=
(
forall (a0: Z) (b0: Z) (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (0 <= a0)) (PreH4 : (0 <= b0)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2 )) (PreH10 : (b_2 <> 0)),
  TT && emp 
|--
  “ (a0 = a) ”
  &&  “ (b0 = b) ”
  &&  “ (0 <= a0) ”
  &&  “ (0 <= b0) ”
  &&  “ (0 <= b_2) ”
  &&  “ (b_2 <= 100000000000000) ”
  &&  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 100000000000000) ”
  &&  “ (GcdLoopState a0 b0 b_2 (a_2 % ( b_2 ) ) ) ”
  &&  emp
) \/
(
forall (a0: Z) (b0: Z) (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (0 <= a0)) (PreH4 : (0 <= b0)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2 )) (PreH10 : (b_2 <> 0)),
  TT && emp 
|--
  “ (GcdLoopState a0 b0 b_2 (a_2 % ( b_2 ) ) ) ”
  &&  “ ((a_2 % ( b_2 ) ) <= 100000000000000) ”
  &&  “ (0 <= (a_2 % ( b_2 ) )) ”
  &&  emp
).

Definition gcd__entail_wit_2_split_goal_1 :=
forall (a0: Z) (b0: Z) (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (0 <= a0)) (PreH4 : (0 <= b0)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2 )) (PreH10 : (b_2 <> 0)),
  (GcdLoopState a0 b0 b_2 (a_2 % ( b_2 ) ) )
.

Definition gcd__entail_wit_2_split_goal_2 :=
forall (a0: Z) (b0: Z) (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (0 <= a0)) (PreH4 : (0 <= b0)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2 )) (PreH10 : (b_2 <> 0)),
  ((a_2 % ( b_2 ) ) <= 100000000000000)
.

Definition gcd__entail_wit_2_split_goal_3 :=
forall (a0: Z) (b0: Z) (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (0 <= a0)) (PreH4 : (0 <= b0)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2 )) (PreH10 : (b_2 <> 0)),
  (0 <= (a_2 % ( b_2 ) ))
.

Definition gcd__return_wit_1 :=
(
forall (a0: Z) (b0: Z) (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (0 <= a0)) (PreH4 : (0 <= b0)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2 )) (PreH10 : (b_2 = 0)),
  TT && emp 
|--
  “ (a_2 = (Zgcd (a0) (b0))) ”
  &&  “ (0 <= a_2) ”
  &&  “ (a_2 <= (a0 + b0 )) ”
  &&  emp
) \/
(
forall (a0: Z) (b0: Z) (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (0 <= a0)) (PreH4 : (0 <= b0)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2 )) (PreH10 : (b_2 = 0)),
  TT && emp 
|--
  “ (a_2 <= (a0 + b0 )) ”
  &&  “ (a_2 = (Zgcd (a0) (b0))) ”
  &&  emp
).

Definition gcd__return_wit_1_split_goal_1 :=
forall (a0: Z) (b0: Z) (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (0 <= a0)) (PreH4 : (0 <= b0)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2 )) (PreH10 : (b_2 = 0)),
  (a_2 <= (a0 + b0 ))
.

Definition gcd__return_wit_1_split_goal_2 :=
forall (a0: Z) (b0: Z) (a: Z) (b: Z) (a_2: Z) (b_2: Z)  (PreH1 : (a0 = a)) (PreH2 : (b0 = b)) (PreH3 : (0 <= a0)) (PreH4 : (0 <= b0)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 <= 100000000000000)) (PreH7 : (0 <= b_2)) (PreH8 : (b_2 <= 100000000000000)) (PreH9 : (GcdLoopState a0 b0 a_2 b_2 )) (PreH10 : (b_2 = 0)),
  (a_2 = (Zgcd (a0) (b0)))
.

(*----- Function order -----*)

Definition order_safety_wit_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (x = x0)) (PreH2 : (modulus = modulus0)) (PreH3 : (phi = phi0)) (PreH4 : (modulus0 <= 100000000000000)) (PreH5 : (OrderInput x0 modulus0 phi0 )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition order_safety_wit_2 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (modulus = 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0 )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition order_safety_wit_3 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (modulus <> 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0 )),
  ((( &( "q" ) )) # UInt64  |->_)
  **  ((( &( "t" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> phi)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition order_safety_wit_4 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((q * q ) <= t)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000001)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderTrialStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (q <> 0) ”
.

Definition order_safety_wit_5 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((q * q ) <= t)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000001)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderTrialStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition order_safety_wit_6 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (2 <= q)) (PreH7 : (q <= 10000000)) (PreH8 : (0 < t)) (PreH9 : (t <= phi)) (PreH10 : (0 < ord)) (PreH11 : (ord <= phi)) (PreH12 : (OrderFactorStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (q <> 0) ”
.

Definition order_safety_wit_7 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (2 <= q)) (PreH7 : (q <= 10000000)) (PreH8 : (0 < t)) (PreH9 : (t <= phi)) (PreH10 : (0 < ord)) (PreH11 : (ord <= phi)) (PreH12 : (OrderFactorStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition order_safety_wit_8 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (q <> 0) ”
.

Definition order_safety_wit_9 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (2 <= q)) (PreH7 : (q <= 10000000)) (PreH8 : (0 < t)) (PreH9 : (t <= phi)) (PreH10 : (0 < ord)) (PreH11 : (ord <= phi)) (PreH12 : (OrderStripStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (q <> 0) ”
.

Definition order_safety_wit_10 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (2 <= q)) (PreH7 : (q <= 10000000)) (PreH8 : (0 < t)) (PreH9 : (t <= phi)) (PreH10 : (0 < ord)) (PreH11 : (ord <= phi)) (PreH12 : (OrderStripStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition order_safety_wit_11 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( q ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (q <> 0) ”
.

Definition order_safety_wit_12 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = ((x^(ord ÷ q )) % ( modulus ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < modulus)) (PreH4 : ((ord % ( q ) ) = 0)) (PreH5 : (x0 = x)) (PreH6 : (modulus0 = modulus)) (PreH7 : (phi0 = phi)) (PreH8 : (1 < modulus)) (PreH9 : (modulus <= 100000000000000)) (PreH10 : (2 <= q)) (PreH11 : (q <= 10000000)) (PreH12 : (0 < t)) (PreH13 : (t <= phi)) (PreH14 : (0 < ord)) (PreH15 : (ord <= phi)) (PreH16 : (OrderStripStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition order_safety_wit_13 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ q )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( q ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : (0 < t)) (PreH14 : (t <= phi)) (PreH15 : (0 < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (q <> 0) ”
.

Definition order_safety_wit_14 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( q ) ) <> 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition order_safety_wit_15 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = ((x^(ord ÷ q )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( q ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : (0 < t)) (PreH14 : (t <= phi)) (PreH15 : (0 < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition order_safety_wit_16 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) <> 0)) (PreH2 : ((q * q ) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition order_safety_wit_17 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((q * q ) > t)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000001)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderTrialStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition order_safety_wit_18 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z)  (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (1 < t)) (PreH7 : (t <= phi)) (PreH8 : (0 < ord)) (PreH9 : (ord <= phi)) (PreH10 : (OrderFinalStateEx x modulus phi t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (t <> 0) ”
.

Definition order_safety_wit_19 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z)  (PreH1 : (x0 = x)) (PreH2 : (modulus0 = modulus)) (PreH3 : (phi0 = phi)) (PreH4 : (1 < modulus)) (PreH5 : (modulus <= 100000000000000)) (PreH6 : (1 < t)) (PreH7 : (t <= phi)) (PreH8 : (0 < ord)) (PreH9 : (ord <= phi)) (PreH10 : (OrderFinalStateEx x modulus phi t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition order_safety_wit_20 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( t ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : (0 < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (t <> 0) ”
.

Definition order_safety_wit_21 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = ((x^(ord ÷ t )) % ( modulus ) ))) (PreH2 : (0 <= retval)) (PreH3 : (retval < modulus)) (PreH4 : ((ord % ( t ) ) = 0)) (PreH5 : (x0 = x)) (PreH6 : (modulus0 = modulus)) (PreH7 : (phi0 = phi)) (PreH8 : (1 < modulus)) (PreH9 : (modulus <= 100000000000000)) (PreH10 : (1 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderFinalStateEx x modulus phi t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition order_safety_wit_22 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ t )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( t ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : (0 < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (t <> 0) ”
.

Definition order_entail_wit_1 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (modulus <> 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0 )),
  TT && emp 
|--
  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= 10000001) ”
  &&  “ (0 < phi) ”
  &&  “ (phi <= phi) ”
  &&  “ (0 < phi) ”
  &&  “ (phi <= phi) ”
  &&  “ (OrderTrialStateEx x modulus phi 2 phi phi ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (modulus <> 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0 )),
  TT && emp 
|--
  “ (OrderTrialStateEx x0 modulus0 phi0 2 phi0 phi0 ) ”
  &&  “ (0 < phi0) ”
  &&  “ (0 < phi0) ”
  &&  “ (1 < modulus0) ”
  &&  emp
).

Definition order_entail_wit_1_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (modulus <> 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0 )),
  (OrderTrialStateEx x0 modulus0 phi0 2 phi0 phi0 )
.

Definition order_entail_wit_1_split_goal_2 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (modulus <> 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0 )),
  (0 < phi0)
.

Definition order_entail_wit_1_split_goal_3 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (modulus <> 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0 )),
  (0 < phi0)
.

Definition order_entail_wit_1_split_goal_4 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (modulus <> 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0 )),
  (1 < modulus0)
.

Definition order_entail_wit_2 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) = 0)) (PreH2 : ((q * q ) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (2 <= q) ”
  &&  “ (q <= 10000000) ”
  &&  “ (0 < t) ”
  &&  “ (t <= phi) ”
  &&  “ (0 < ord) ”
  &&  “ (ord <= phi) ”
  &&  “ (OrderFactorStateEx x modulus phi q t ord ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) = 0)) (PreH2 : ((q * q ) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (OrderFactorStateEx x0 modulus0 phi0 q t ord ) ”
  &&  “ (q <= 10000000) ”
  &&  emp
).

Definition order_entail_wit_2_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) = 0)) (PreH2 : ((q * q ) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  (OrderFactorStateEx x0 modulus0 phi0 q t ord )
.

Definition order_entail_wit_2_split_goal_2 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) = 0)) (PreH2 : ((q * q ) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  (q <= 10000000)
.

Definition order_entail_wit_3 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (2 <= q) ”
  &&  “ (q <= 10000000) ”
  &&  “ (0 < (t ÷ q )) ”
  &&  “ ((t ÷ q ) <= phi) ”
  &&  “ (0 < ord) ”
  &&  “ (ord <= phi) ”
  &&  “ (OrderFactorStateEx x modulus phi q (t ÷ q ) ord ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (OrderFactorStateEx x0 modulus0 phi0 q (t ÷ q ) ord ) ”
  &&  “ ((t ÷ q ) <= phi0) ”
  &&  “ (0 < (t ÷ q )) ”
  &&  emp
).

Definition order_entail_wit_3_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord )),
  (OrderFactorStateEx x0 modulus0 phi0 q (t ÷ q ) ord )
.

Definition order_entail_wit_3_split_goal_2 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord )),
  ((t ÷ q ) <= phi0)
.

Definition order_entail_wit_3_split_goal_3 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord )),
  (0 < (t ÷ q ))
.

Definition order_entail_wit_4 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) <> 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (2 <= q) ”
  &&  “ (q <= 10000000) ”
  &&  “ (0 < t) ”
  &&  “ (t <= phi) ”
  &&  “ (0 < ord) ”
  &&  “ (ord <= phi) ”
  &&  “ (OrderStripStateEx x modulus phi q t ord ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) <> 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (OrderStripStateEx x0 modulus0 phi0 q t ord ) ”
  &&  emp
).

Definition order_entail_wit_4_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) <> 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderFactorStateEx x modulus phi q t ord )),
  (OrderStripStateEx x0 modulus0 phi0 q t ord )
.

Definition order_entail_wit_5 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ q )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( q ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : (0 < t)) (PreH14 : (t <= phi)) (PreH15 : (0 < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (2 <= q) ”
  &&  “ (q <= 10000000) ”
  &&  “ (0 < t) ”
  &&  “ (t <= phi) ”
  &&  “ (0 < (ord ÷ q )) ”
  &&  “ ((ord ÷ q ) <= phi) ”
  &&  “ (OrderStripStateEx x modulus phi q t (ord ÷ q ) ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ q )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( q ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : (0 < t)) (PreH14 : (t <= phi)) (PreH15 : (0 < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (OrderStripStateEx x0 modulus0 phi0 q t (ord ÷ q ) ) ”
  &&  “ ((ord ÷ q ) <= phi0) ”
  &&  “ (0 < (ord ÷ q )) ”
  &&  emp
).

Definition order_entail_wit_5_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ q )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( q ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : (0 < t)) (PreH14 : (t <= phi)) (PreH15 : (0 < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord )),
  (OrderStripStateEx x0 modulus0 phi0 q t (ord ÷ q ) )
.

Definition order_entail_wit_5_split_goal_2 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ q )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( q ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : (0 < t)) (PreH14 : (t <= phi)) (PreH15 : (0 < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord )),
  ((ord ÷ q ) <= phi0)
.

Definition order_entail_wit_5_split_goal_3 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ q )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( q ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : (0 < t)) (PreH14 : (t <= phi)) (PreH15 : (0 < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord )),
  (0 < (ord ÷ q ))
.

Definition order_entail_wit_6_1 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( q ) ) <> 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (2 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= 10000001) ”
  &&  “ (0 < t) ”
  &&  “ (t <= phi) ”
  &&  “ (0 < ord) ”
  &&  “ (ord <= phi) ”
  &&  “ (OrderTrialStateEx x modulus phi (q + 1 ) t ord ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( q ) ) <> 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (OrderTrialStateEx x0 modulus0 phi0 (q + 1 ) t ord ) ”
  &&  emp
).

Definition order_entail_wit_6_1_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( q ) ) <> 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord )),
  (OrderTrialStateEx x0 modulus0 phi0 (q + 1 ) t ord )
.

Definition order_entail_wit_6_2 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = ((x^(ord ÷ q )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( q ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : (0 < t)) (PreH14 : (t <= phi)) (PreH15 : (0 < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (2 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= 10000001) ”
  &&  “ (0 < t) ”
  &&  “ (t <= phi) ”
  &&  “ (0 < ord) ”
  &&  “ (ord <= phi) ”
  &&  “ (OrderTrialStateEx x modulus phi (q + 1 ) t ord ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = ((x^(ord ÷ q )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( q ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : (0 < t)) (PreH14 : (t <= phi)) (PreH15 : (0 < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (OrderTrialStateEx x0 modulus0 phi0 (q + 1 ) t ord ) ”
  &&  emp
).

Definition order_entail_wit_6_2_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = ((x^(ord ÷ q )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( q ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (2 <= q)) (PreH12 : (q <= 10000000)) (PreH13 : (0 < t)) (PreH14 : (t <= phi)) (PreH15 : (0 < ord)) (PreH16 : (ord <= phi)) (PreH17 : (OrderStripStateEx x modulus phi q t ord )),
  (OrderTrialStateEx x0 modulus0 phi0 (q + 1 ) t ord )
.

Definition order_entail_wit_6_3 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) <> 0)) (PreH2 : ((q * q ) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (2 <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= 10000001) ”
  &&  “ (0 < t) ”
  &&  “ (t <= phi) ”
  &&  “ (0 < ord) ”
  &&  “ (ord <= phi) ”
  &&  “ (OrderTrialStateEx x modulus phi (q + 1 ) t ord ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) <> 0)) (PreH2 : ((q * q ) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (OrderTrialStateEx x0 modulus0 phi0 (q + 1 ) t ord ) ”
  &&  “ ((q + 1 ) <= 10000001) ”
  &&  emp
).

Definition order_entail_wit_6_3_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) <> 0)) (PreH2 : ((q * q ) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  (OrderTrialStateEx x0 modulus0 phi0 (q + 1 ) t ord )
.

Definition order_entail_wit_6_3_split_goal_2 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((t % ( q ) ) <> 0)) (PreH2 : ((q * q ) <= t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  ((q + 1 ) <= 10000001)
.

Definition order_entail_wit_7 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (t > 1)) (PreH2 : ((q * q ) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (1 < t) ”
  &&  “ (t <= phi) ”
  &&  “ (0 < ord) ”
  &&  “ (ord <= phi) ”
  &&  “ (OrderFinalStateEx x modulus phi t ord ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (t > 1)) (PreH2 : ((q * q ) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (OrderFinalStateEx x0 modulus0 phi0 t ord ) ”
  &&  emp
).

Definition order_entail_wit_7_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (t > 1)) (PreH2 : ((q * q ) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  (OrderFinalStateEx x0 modulus0 phi0 t ord )
.

Definition order_entail_wit_8 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ t )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( t ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : (0 < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord )),
  TT && emp 
|--
  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (1 < t) ”
  &&  “ (t <= phi) ”
  &&  “ (0 < (ord ÷ t )) ”
  &&  “ ((ord ÷ t ) <= phi) ”
  &&  “ (OrderFinalStateEx x modulus phi t (ord ÷ t ) ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ t )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( t ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : (0 < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord )),
  TT && emp 
|--
  “ (OrderFinalStateEx x0 modulus0 phi0 t (ord ÷ t ) ) ”
  &&  “ ((ord ÷ t ) <= phi0) ”
  &&  “ (0 < (ord ÷ t )) ”
  &&  emp
).

Definition order_entail_wit_8_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ t )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( t ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : (0 < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord )),
  (OrderFinalStateEx x0 modulus0 phi0 t (ord ÷ t ) )
.

Definition order_entail_wit_8_split_goal_2 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ t )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( t ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : (0 < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord )),
  ((ord ÷ t ) <= phi0)
.

Definition order_entail_wit_8_split_goal_3 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = ((x^(ord ÷ t )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( t ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : (0 < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord )),
  (0 < (ord ÷ t ))
.

Definition order_return_wit_1 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( t ) ) <> 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : (0 < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord )),
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( t ) ) <> 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : (0 < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord )),
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord ) ”
  &&  emp
).

Definition order_return_wit_1_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( t ) ) <> 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : (0 < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord )),
  (OrderResult x0 modulus0 ord )
.

Definition order_return_wit_2 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = ((x^(ord ÷ t )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( t ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : (0 < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord )),
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = ((x^(ord ÷ t )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( t ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : (0 < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord )),
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord ) ”
  &&  emp
).

Definition order_return_wit_2_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = ((x^(ord ÷ t )) % ( modulus ) ))) (PreH3 : (0 <= retval)) (PreH4 : (retval < modulus)) (PreH5 : ((ord % ( t ) ) = 0)) (PreH6 : (x0 = x)) (PreH7 : (modulus0 = modulus)) (PreH8 : (phi0 = phi)) (PreH9 : (1 < modulus)) (PreH10 : (modulus <= 100000000000000)) (PreH11 : (1 < t)) (PreH12 : (t <= phi)) (PreH13 : (0 < ord)) (PreH14 : (ord <= phi)) (PreH15 : (OrderFinalStateEx x modulus phi t ord )),
  (OrderResult x0 modulus0 ord )
.

Definition order_return_wit_3 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (t <= 1)) (PreH2 : ((q * q ) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (t <= 1)) (PreH2 : ((q * q ) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (OrderResult x0 modulus0 ord ) ”
  &&  emp
).

Definition order_return_wit_3_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (t <= 1)) (PreH2 : ((q * q ) > t)) (PreH3 : (x0 = x)) (PreH4 : (modulus0 = modulus)) (PreH5 : (phi0 = phi)) (PreH6 : (1 < modulus)) (PreH7 : (modulus <= 100000000000000)) (PreH8 : (2 <= q)) (PreH9 : (q <= 10000001)) (PreH10 : (0 < t)) (PreH11 : (t <= phi)) (PreH12 : (0 < ord)) (PreH13 : (ord <= phi)) (PreH14 : (OrderTrialStateEx x modulus phi q t ord )),
  (OrderResult x0 modulus0 ord )
.

Definition order_return_wit_4 :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (modulus = 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0 )),
  TT && emp 
|--
  “ (OrderResult x0 modulus0 1 ) ”
  &&  emp
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (modulus = 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0 )),
  TT && emp 
|--
  “ (OrderResult x0 modulus0 1 ) ”
  &&  emp
).

Definition order_return_wit_4_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z)  (PreH1 : (modulus = 1)) (PreH2 : (x = x0)) (PreH3 : (modulus = modulus0)) (PreH4 : (phi = phi0)) (PreH5 : (modulus0 <= 100000000000000)) (PreH6 : (OrderInput x0 modulus0 phi0 )),
  (OrderResult x0 modulus0 1 )
.

Definition order_partial_solve_wit_1_pure :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( q ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ ((ord ÷ q ) <= 100000000000000) ”
  &&  “ (0 <= (ord ÷ q )) ”
  &&  “ (x0 <= UINT64_MAX) ”
  &&  “ (0 <= x0) ”
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (ord <= UINT64_MAX)) (PreH2 : (t <= UINT64_MAX)) (PreH3 : (q <= UINT64_MAX)) (PreH4 : (phi <= UINT64_MAX)) (PreH5 : (modulus <= UINT64_MAX)) (PreH6 : (x <= UINT64_MAX)) (PreH7 : (ord >= 0)) (PreH8 : (t >= 0)) (PreH9 : (q >= 0)) (PreH10 : (phi >= 0)) (PreH11 : (modulus >= 0)) (PreH12 : (x >= 0)) (PreH13 : ((ord % ( q ) ) = 0)) (PreH14 : (x0 = x)) (PreH15 : (modulus0 = modulus)) (PreH16 : (phi0 = phi)) (PreH17 : (1 < modulus)) (PreH18 : (modulus <= 100000000000000)) (PreH19 : (2 <= q)) (PreH20 : (q <= 10000000)) (PreH21 : (0 < t)) (PreH22 : (t <= phi)) (PreH23 : (0 < ord)) (PreH24 : (ord <= phi)) (PreH25 : (OrderStripStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (0 <= (ord ÷ q )) ”
  &&  “ ((ord ÷ q ) <= 100000000000000) ”
).

Definition order_partial_solve_wit_1_pure_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (ord <= UINT64_MAX)) (PreH2 : (t <= UINT64_MAX)) (PreH3 : (q <= UINT64_MAX)) (PreH4 : (phi <= UINT64_MAX)) (PreH5 : (modulus <= UINT64_MAX)) (PreH6 : (x <= UINT64_MAX)) (PreH7 : (ord >= 0)) (PreH8 : (t >= 0)) (PreH9 : (q >= 0)) (PreH10 : (phi >= 0)) (PreH11 : (modulus >= 0)) (PreH12 : (x >= 0)) (PreH13 : ((ord % ( q ) ) = 0)) (PreH14 : (x0 = x)) (PreH15 : (modulus0 = modulus)) (PreH16 : (phi0 = phi)) (PreH17 : (1 < modulus)) (PreH18 : (modulus <= 100000000000000)) (PreH19 : (2 <= q)) (PreH20 : (q <= 10000000)) (PreH21 : (0 < t)) (PreH22 : (t <= phi)) (PreH23 : (0 < ord)) (PreH24 : (ord <= phi)) (PreH25 : (OrderStripStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (0 <= (ord ÷ q )) ”
.

Definition order_partial_solve_wit_1_pure_split_goal_2 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : (ord <= UINT64_MAX)) (PreH2 : (t <= UINT64_MAX)) (PreH3 : (q <= UINT64_MAX)) (PreH4 : (phi <= UINT64_MAX)) (PreH5 : (modulus <= UINT64_MAX)) (PreH6 : (x <= UINT64_MAX)) (PreH7 : (ord >= 0)) (PreH8 : (t >= 0)) (PreH9 : (q >= 0)) (PreH10 : (phi >= 0)) (PreH11 : (modulus >= 0)) (PreH12 : (x >= 0)) (PreH13 : ((ord % ( q ) ) = 0)) (PreH14 : (x0 = x)) (PreH15 : (modulus0 = modulus)) (PreH16 : (phi0 = phi)) (PreH17 : (1 < modulus)) (PreH18 : (modulus <= 100000000000000)) (PreH19 : (2 <= q)) (PreH20 : (q <= 10000000)) (PreH21 : (0 < t)) (PreH22 : (t <= phi)) (PreH23 : (0 < ord)) (PreH24 : (ord <= phi)) (PreH25 : (OrderStripStateEx x modulus phi q t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "q" ) )) # UInt64  |-> q)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ ((ord ÷ q ) <= 100000000000000) ”
.

Definition order_partial_solve_wit_1_aux :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (q: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( q ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (2 <= q)) (PreH8 : (q <= 10000000)) (PreH9 : (0 < t)) (PreH10 : (t <= phi)) (PreH11 : (0 < ord)) (PreH12 : (ord <= phi)) (PreH13 : (OrderStripStateEx x modulus phi q t ord )),
  TT && emp 
|--
  “ (x = x) ”
  &&  “ ((ord ÷ q ) = (ord ÷ q )) ”
  &&  “ (modulus = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= UINT64_MAX) ”
  &&  “ (0 <= (ord ÷ q )) ”
  &&  “ ((ord ÷ q ) <= 100000000000000) ”
  &&  “ ((ord % ( q ) ) = 0) ”
  &&  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (2 <= q) ”
  &&  “ (q <= 10000000) ”
  &&  “ (0 < t) ”
  &&  “ (t <= phi) ”
  &&  “ (0 < ord) ”
  &&  “ (ord <= phi) ”
  &&  “ (OrderStripStateEx x modulus phi q t ord ) ”
  &&  emp
.

Definition order_partial_solve_wit_1 := order_partial_solve_wit_1_pure -> order_partial_solve_wit_1_aux.

Definition order_partial_solve_wit_2_pure :=
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( t ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : (0 < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ ((ord ÷ t ) <= 100000000000000) ”
  &&  “ (0 <= (ord ÷ t )) ”
  &&  “ (x0 <= UINT64_MAX) ”
  &&  “ (0 <= x0) ”
) \/
(
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z)  (PreH1 : (ord <= UINT64_MAX)) (PreH2 : (t <= UINT64_MAX)) (PreH3 : (phi <= UINT64_MAX)) (PreH4 : (modulus <= UINT64_MAX)) (PreH5 : (x <= UINT64_MAX)) (PreH6 : (ord >= 0)) (PreH7 : (t >= 0)) (PreH8 : (phi >= 0)) (PreH9 : (modulus >= 0)) (PreH10 : (x >= 0)) (PreH11 : ((ord % ( t ) ) = 0)) (PreH12 : (x0 = x)) (PreH13 : (modulus0 = modulus)) (PreH14 : (phi0 = phi)) (PreH15 : (1 < modulus)) (PreH16 : (modulus <= 100000000000000)) (PreH17 : (1 < t)) (PreH18 : (t <= phi)) (PreH19 : (0 < ord)) (PreH20 : (ord <= phi)) (PreH21 : (OrderFinalStateEx x modulus phi t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (0 <= (ord ÷ t )) ”
  &&  “ ((ord ÷ t ) <= 100000000000000) ”
).

Definition order_partial_solve_wit_2_pure_split_goal_1 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z)  (PreH1 : (ord <= UINT64_MAX)) (PreH2 : (t <= UINT64_MAX)) (PreH3 : (phi <= UINT64_MAX)) (PreH4 : (modulus <= UINT64_MAX)) (PreH5 : (x <= UINT64_MAX)) (PreH6 : (ord >= 0)) (PreH7 : (t >= 0)) (PreH8 : (phi >= 0)) (PreH9 : (modulus >= 0)) (PreH10 : (x >= 0)) (PreH11 : ((ord % ( t ) ) = 0)) (PreH12 : (x0 = x)) (PreH13 : (modulus0 = modulus)) (PreH14 : (phi0 = phi)) (PreH15 : (1 < modulus)) (PreH16 : (modulus <= 100000000000000)) (PreH17 : (1 < t)) (PreH18 : (t <= phi)) (PreH19 : (0 < ord)) (PreH20 : (ord <= phi)) (PreH21 : (OrderFinalStateEx x modulus phi t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ (0 <= (ord ÷ t )) ”
.

Definition order_partial_solve_wit_2_pure_split_goal_2 :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z)  (PreH1 : (ord <= UINT64_MAX)) (PreH2 : (t <= UINT64_MAX)) (PreH3 : (phi <= UINT64_MAX)) (PreH4 : (modulus <= UINT64_MAX)) (PreH5 : (x <= UINT64_MAX)) (PreH6 : (ord >= 0)) (PreH7 : (t >= 0)) (PreH8 : (phi >= 0)) (PreH9 : (modulus >= 0)) (PreH10 : (x >= 0)) (PreH11 : ((ord % ( t ) ) = 0)) (PreH12 : (x0 = x)) (PreH13 : (modulus0 = modulus)) (PreH14 : (phi0 = phi)) (PreH15 : (1 < modulus)) (PreH16 : (modulus <= 100000000000000)) (PreH17 : (1 < t)) (PreH18 : (t <= phi)) (PreH19 : (0 < ord)) (PreH20 : (ord <= phi)) (PreH21 : (OrderFinalStateEx x modulus phi t ord )),
  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "modulus" ) )) # UInt64  |-> modulus)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "t" ) )) # UInt64  |-> t)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
|--
  “ ((ord ÷ t ) <= 100000000000000) ”
.

Definition order_partial_solve_wit_2_aux :=
forall (x0: Z) (modulus0: Z) (phi0: Z) (x: Z) (modulus: Z) (phi: Z) (t: Z) (ord: Z)  (PreH1 : ((ord % ( t ) ) = 0)) (PreH2 : (x0 = x)) (PreH3 : (modulus0 = modulus)) (PreH4 : (phi0 = phi)) (PreH5 : (1 < modulus)) (PreH6 : (modulus <= 100000000000000)) (PreH7 : (1 < t)) (PreH8 : (t <= phi)) (PreH9 : (0 < ord)) (PreH10 : (ord <= phi)) (PreH11 : (OrderFinalStateEx x modulus phi t ord )),
  TT && emp 
|--
  “ (x = x) ”
  &&  “ ((ord ÷ t ) = (ord ÷ t )) ”
  &&  “ (modulus = modulus) ”
  &&  “ (1 <= modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= UINT64_MAX) ”
  &&  “ (0 <= (ord ÷ t )) ”
  &&  “ ((ord ÷ t ) <= 100000000000000) ”
  &&  “ ((ord % ( t ) ) = 0) ”
  &&  “ (x0 = x) ”
  &&  “ (modulus0 = modulus) ”
  &&  “ (phi0 = phi) ”
  &&  “ (1 < modulus) ”
  &&  “ (modulus <= 100000000000000) ”
  &&  “ (1 < t) ”
  &&  “ (t <= phi) ”
  &&  “ (0 < ord) ”
  &&  “ (ord <= phi) ”
  &&  “ (OrderFinalStateEx x modulus phi t ord ) ”
  &&  emp
.

Definition order_partial_solve_wit_2 := order_partial_solve_wit_2_pure -> order_partial_solve_wit_2_aux.

(*----- Function walk -----*)

Definition walk_safety_wit_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (i = factor_count)) (PreH2 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH4 : (0 <= i)) (PreH5 : (i <= factor_count)) (PreH6 : (WalkGlobalBounds m x_value )) (PreH7 : (WalkMachineBounds m d phi ord )) (PreH8 : (0 < ord)) (PreH9 : (ValidFactorTable m pr_values pe_values )) (PreH10 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> before)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition walk_safety_wit_2 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (d > 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value )) (PreH8 : (WalkMachineBounds m d phi ord )) (PreH9 : (0 < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> before)
|--
  “ (ord <> 0) ”
.

Definition walk_safety_wit_3 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1 ) d phi ord )) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> before)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition walk_safety_wit_4 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1 ) d phi ord )) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> before)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition walk_safety_wit_5 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 )),
  ((( &( "ph" ) )) # UInt64  |->_)
  **  ((( &( "pk" ) )) # UInt64  |-> 1)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  ((( &( "p" ) )) # UInt64  |-> (Znth (i - 0 ) pr_values 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition walk_safety_wit_6 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 )),
  ((( &( "pk" ) )) # UInt64  |->_)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  ((( &( "p" ) )) # UInt64  |-> (Znth (i - 0 ) pr_values 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition walk_safety_wit_7 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 )),
  ((( &( "e" ) )) # UInt64  |->_)
  **  ((( &( "ph" ) )) # UInt64  |-> 1)
  **  ((( &( "pk" ) )) # UInt64  |-> 1)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  ((( &( "p" ) )) # UInt64  |-> (Znth (i - 0 ) pr_values 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition walk_safety_wit_8 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH2 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH4 : (0 <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH8 : (p = (Znth i pr_values 0))) (PreH9 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH10 : (WalkGlobalBounds m x_value )) (PreH11 : (WalkMachineBounds m d phi ord )) (PreH12 : (0 < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values )) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> (unsigned_last_nbits ((pk * p )) (64)))
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition walk_safety_wit_9 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH9 : (p = (Znth i pr_values 0))) (PreH10 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> (unsigned_last_nbits ((pk * p )) (64)))
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition walk_safety_wit_10 :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH9 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH10 : (WalkGlobalBounds m x_value )) (PreH11 : (WalkMachineBounds m d phi ord )) (PreH12 : (0 < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values )) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "o" ) )) # UInt64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (pk <> 0) ”
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH9 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH10 : (WalkGlobalBounds m x_value )) (PreH11 : (WalkMachineBounds m d phi ord )) (PreH12 : (0 < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values )) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "o" ) )) # UInt64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (pk <> 0) ”
).

Definition walk_safety_wit_10_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH9 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH10 : (WalkGlobalBounds m x_value )) (PreH11 : (WalkMachineBounds m d phi ord )) (PreH12 : (0 < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values )) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "o" ) )) # UInt64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (pk <> 0) ”
.

Definition walk_safety_wit_11 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "g" ) )) # UInt64  |-> g)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  ((( &( "o" ) )) # UInt64  |-> o)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (g <> 0) ”
.

Definition walk_safety_wit_12 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "g" ) )) # UInt64  |-> g)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  ((( &( "o" ) )) # UInt64  |-> o)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition walk_safety_wit_13 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "g" ) )) # UInt64  |-> g)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  ((( &( "o" ) )) # UInt64  |-> o)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition walk_safety_wit_14 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (current + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((unsigned_last_nbits ((d * pk )) (64)))) ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition walk_entail_wit_1 :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (i <> factor_count)) (PreH2 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH4 : (0 <= i)) (PreH5 : (i <= factor_count)) (PreH6 : (WalkGlobalBounds m x_value )) (PreH7 : (WalkMachineBounds m d phi ord )) (PreH8 : (0 < ord)) (PreH9 : (ValidFactorTable m pr_values pe_values )) (PreH10 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> before)
|--
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value (i + 1 ) d phi ord ) ”
  &&  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) ) ”
  &&  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> before)
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (i <> factor_count)) (PreH2 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH4 : (0 <= i)) (PreH5 : (i <= factor_count)) (PreH6 : (WalkGlobalBounds m x_value )) (PreH7 : (WalkMachineBounds m d phi ord )) (PreH8 : (0 < ord)) (PreH9 : (ValidFactorTable m pr_values pe_values )) (PreH10 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  TT && emp 
|--
  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value (i + 1 ) d phi ord ) ”
  &&  emp
).

Definition walk_entail_wit_1_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (i <> factor_count)) (PreH2 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH4 : (0 <= i)) (PreH5 : (i <= factor_count)) (PreH6 : (WalkGlobalBounds m x_value )) (PreH7 : (WalkMachineBounds m d phi ord )) (PreH8 : (0 < ord)) (PreH9 : (ValidFactorTable m pr_values pe_values )) (PreH10 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) )
.

Definition walk_entail_wit_1_split_goal_2 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (i <> factor_count)) (PreH2 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH4 : (0 <= i)) (PreH5 : (i <= factor_count)) (PreH6 : (WalkGlobalBounds m x_value )) (PreH7 : (WalkMachineBounds m d phi ord )) (PreH8 : (0 < ord)) (PreH9 : (ValidFactorTable m pr_values pe_values )) (PreH10 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  (PrefixChoice pr_values pe_values x_value (i + 1 ) d phi ord )
.

Definition walk_entail_wit_2 :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1 ) d phi ord )) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ))
|--
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) ) ”
  &&  “ (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ))
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1 ) d phi ord )) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) )),
  TT && emp 
|--
  “ (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 ) ”
  &&  emp
).

Definition walk_entail_wit_2_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1 ) d phi ord )) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) )),
  (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 )
.

Definition walk_entail_wit_3 :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ))
|--
  EX (current: Z) ,
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= ((Znth i pe_values 0) + 1 )) ”
  &&  “ ((Znth (i - 0 ) pr_values 0) = (Znth i pr_values 0)) ”
  &&  “ (WalkExponentState m (Znth (i - 0 ) pr_values 0) 1 (Znth i pe_values 0) 1 1 ) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkPendingState pr_values pe_values m x_value i d before current 1 ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 )),
  TT && emp 
|--
  “ (WalkExponentState m (Znth (i - 0 ) pr_values 0) 1 (Znth i pe_values 0) 1 1 ) ”
  &&  “ ((Znth (i - 0 ) pr_values 0) = (Znth i pr_values 0)) ”
  &&  “ (1 <= ((Znth i pe_values 0) + 1 )) ”
  &&  emp
).

Definition walk_entail_wit_3_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 )),
  (WalkExponentState m (Znth (i - 0 ) pr_values 0) 1 (Znth i pe_values 0) 1 1 )
.

Definition walk_entail_wit_3_split_goal_2 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 )),
  ((Znth (i - 0 ) pr_values 0) = (Znth i pr_values 0))
.

Definition walk_entail_wit_3_split_goal_3 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 )),
  (1 <= ((Znth i pe_values 0) + 1 ))
.

Definition walk_entail_wit_4_1 :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH9 : (p = (Znth i pr_values 0))) (PreH10 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  EX (current_2: Z) ,
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (1 <= e) ”
  &&  “ (e <= (Znth i pe_values 0)) ”
  &&  “ (p = (Znth i pr_values 0)) ”
  &&  “ (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((p - 1 )) (64)) ) ”
  &&  “ (OrderInput (x_value % ( (unsigned_last_nbits ((pk * p )) (64)) ) ) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((p - 1 )) (64)) ) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkPendingState pr_values pe_values m x_value i d before current_2 e ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current_2)
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH9 : (p = (Znth i pr_values 0))) (PreH10 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  TT && emp 
|--
  “ (OrderInput (x_value % ( (unsigned_last_nbits ((pk * p )) (64)) ) ) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((p - 1 )) (64)) ) ”
  &&  “ (WalkExponentState m p (1 + 1 ) (Znth i pe_values 0) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((p - 1 )) (64)) ) ”
  &&  “ (1 <= (Znth i pe_values 0)) ”
  &&  emp
).

Definition walk_entail_wit_4_1_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH9 : (p = (Znth i pr_values 0))) (PreH10 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (OrderInput (x_value % ( (unsigned_last_nbits ((pk * p )) (64)) ) ) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((p - 1 )) (64)) )
.

Definition walk_entail_wit_4_1_split_goal_2 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH9 : (p = (Znth i pr_values 0))) (PreH10 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (WalkExponentState m p (1 + 1 ) (Znth i pe_values 0) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((p - 1 )) (64)) )
.

Definition walk_entail_wit_4_1_split_goal_3 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e = 1)) (PreH2 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH9 : (p = (Znth i pr_values 0))) (PreH10 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (1 <= (Znth i pe_values 0))
.

Definition walk_entail_wit_4_2 :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e <> 1)) (PreH2 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH9 : (p = (Znth i pr_values 0))) (PreH10 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  EX (current_2: Z) ,
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (1 <= e) ”
  &&  “ (e <= (Znth i pe_values 0)) ”
  &&  “ (p = (Znth i pr_values 0)) ”
  &&  “ (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((ph * p )) (64)) ) ”
  &&  “ (OrderInput (x_value % ( (unsigned_last_nbits ((pk * p )) (64)) ) ) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((ph * p )) (64)) ) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkPendingState pr_values pe_values m x_value i d before current_2 e ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current_2)
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e <> 1)) (PreH2 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH9 : (p = (Znth i pr_values 0))) (PreH10 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  TT && emp 
|--
  “ (OrderInput (x_value % ( (unsigned_last_nbits ((pk * p )) (64)) ) ) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((ph * p )) (64)) ) ”
  &&  “ (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((ph * p )) (64)) ) ”
  &&  “ (e <= (Znth i pe_values 0)) ”
  &&  emp
).

Definition walk_entail_wit_4_2_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e <> 1)) (PreH2 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH9 : (p = (Znth i pr_values 0))) (PreH10 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (OrderInput (x_value % ( (unsigned_last_nbits ((pk * p )) (64)) ) ) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((ph * p )) (64)) )
.

Definition walk_entail_wit_4_2_split_goal_2 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e <> 1)) (PreH2 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH9 : (p = (Znth i pr_values 0))) (PreH10 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) (unsigned_last_nbits ((pk * p )) (64)) (unsigned_last_nbits ((ph * p )) (64)) )
.

Definition walk_entail_wit_4_2_split_goal_3 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e <> 1)) (PreH2 : (e <= (Znth (i - 0 ) pe_values 0))) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i < factor_count)) (PreH7 : (1 <= e)) (PreH8 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH9 : (p = (Znth i pr_values 0))) (PreH10 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (e <= (Znth i pe_values 0))
.

Definition walk_entail_wit_5 :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= (ord + retval ))) (PreH4 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH5 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH7 : (0 <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values 0))) (PreH11 : (p = (Znth i pr_values 0))) (PreH12 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH13 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH14 : (WalkGlobalBounds m x_value )) (PreH15 : (WalkMachineBounds m d phi ord )) (PreH16 : (0 < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values )) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  EX (current_2: Z) ,
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (1 <= e) ”
  &&  “ (e <= (Znth i pe_values 0)) ”
  &&  “ (p = (Znth i pr_values 0)) ”
  &&  “ (0 < retval_2) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph ) ”
  &&  “ (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ retval_2 ) * retval ) ) ”
  &&  “ (PrimePowerTransition x_value d phi ord p e pk ph retval retval_2 (d * pk ) (phi * ph ) ((ord ÷ retval_2 ) * retval ) ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ retval_2 ) * retval ) ) ”
  &&  “ (WalkBudget m current_2 (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) ) ”
  &&  “ (WalkPendingState pr_values pe_values m x_value i d before current_2 e ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current_2)
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= (ord + retval ))) (PreH4 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH5 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH7 : (0 <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values 0))) (PreH11 : (p = (Znth i pr_values 0))) (PreH12 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH13 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH14 : (WalkGlobalBounds m x_value )) (PreH15 : (WalkMachineBounds m d phi ord )) (PreH16 : (0 < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values )) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  TT && emp 
|--
  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ retval_2 ) * retval ) ) ”
  &&  “ (PrimePowerTransition x_value d phi ord p e pk ph retval retval_2 (d * pk ) (phi * ph ) ((ord ÷ retval_2 ) * retval ) ) ”
  &&  “ (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ retval_2 ) * retval ) ) ”
  &&  “ (0 < retval_2) ”
  &&  emp
).

Definition walk_entail_wit_5_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= (ord + retval ))) (PreH4 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH5 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH7 : (0 <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values 0))) (PreH11 : (p = (Znth i pr_values 0))) (PreH12 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH13 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH14 : (WalkGlobalBounds m x_value )) (PreH15 : (WalkMachineBounds m d phi ord )) (PreH16 : (0 < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values )) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )
.

Definition walk_entail_wit_5_split_goal_2 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= (ord + retval ))) (PreH4 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH5 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH7 : (0 <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values 0))) (PreH11 : (p = (Znth i pr_values 0))) (PreH12 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH13 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH14 : (WalkGlobalBounds m x_value )) (PreH15 : (WalkMachineBounds m d phi ord )) (PreH16 : (0 < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values )) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ retval_2 ) * retval ) )
.

Definition walk_entail_wit_5_split_goal_3 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= (ord + retval ))) (PreH4 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH5 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH7 : (0 <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values 0))) (PreH11 : (p = (Znth i pr_values 0))) (PreH12 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH13 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH14 : (WalkGlobalBounds m x_value )) (PreH15 : (WalkMachineBounds m d phi ord )) (PreH16 : (0 < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values )) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (PrimePowerTransition x_value d phi ord p e pk ph retval retval_2 (d * pk ) (phi * ph ) ((ord ÷ retval_2 ) * retval ) )
.

Definition walk_entail_wit_5_split_goal_4 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= (ord + retval ))) (PreH4 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH5 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH7 : (0 <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values 0))) (PreH11 : (p = (Znth i pr_values 0))) (PreH12 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH13 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH14 : (WalkGlobalBounds m x_value )) (PreH15 : (WalkMachineBounds m d phi ord )) (PreH16 : (0 < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values )) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ retval_2 ) * retval ) )
.

Definition walk_entail_wit_5_split_goal_5 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (ord) (retval)))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= (ord + retval ))) (PreH4 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH5 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH6 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH7 : (0 <= i)) (PreH8 : (i < factor_count)) (PreH9 : (1 <= e)) (PreH10 : (e <= (Znth i pe_values 0))) (PreH11 : (p = (Znth i pr_values 0))) (PreH12 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH13 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH14 : (WalkGlobalBounds m x_value )) (PreH15 : (WalkMachineBounds m d phi ord )) (PreH16 : (0 < ord)) (PreH17 : (ValidFactorTable m pr_values pe_values )) (PreH18 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (0 < retval_2)
.

Definition walk_entail_wit_6 :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (current + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((unsigned_last_nbits ((d * pk )) (64)))) ))
|--
  EX (current_2: Z) ,
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (1 <= (unsigned_last_nbits ((e + 1 )) (64))) ”
  &&  “ ((unsigned_last_nbits ((e + 1 )) (64)) <= ((Znth i pe_values 0) + 1 )) ”
  &&  “ (p = (Znth i pr_values 0)) ”
  &&  “ (WalkExponentState m p (unsigned_last_nbits ((e + 1 )) (64)) (Znth i pe_values 0) pk ph ) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkPendingState pr_values pe_values m x_value i d before current_2 (unsigned_last_nbits ((e + 1 )) (64)) ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current_2)
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  TT && emp 
|--
  “ (WalkPendingState pr_values pe_values m x_value i d before (current + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((unsigned_last_nbits ((d * pk )) (64)))) ) (unsigned_last_nbits ((e + 1 )) (64)) ) ”
  &&  “ (WalkExponentState m p (unsigned_last_nbits ((e + 1 )) (64)) (Znth i pe_values 0) pk ph ) ”
  &&  “ ((unsigned_last_nbits ((e + 1 )) (64)) <= ((Znth i pe_values 0) + 1 )) ”
  &&  “ (1 <= (unsigned_last_nbits ((e + 1 )) (64))) ”
  &&  emp
).

Definition walk_entail_wit_6_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (WalkPendingState pr_values pe_values m x_value i d before (current + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((unsigned_last_nbits ((d * pk )) (64)))) ) (unsigned_last_nbits ((e + 1 )) (64)) )
.

Definition walk_entail_wit_6_split_goal_2 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (WalkExponentState m p (unsigned_last_nbits ((e + 1 )) (64)) (Znth i pe_values 0) pk ph )
.

Definition walk_entail_wit_6_split_goal_3 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((unsigned_last_nbits ((e + 1 )) (64)) <= ((Znth i pe_values 0) + 1 ))
.

Definition walk_entail_wit_6_split_goal_4 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (1 <= (unsigned_last_nbits ((e + 1 )) (64)))
.

Definition walk_return_wit_1 :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (d > 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value )) (PreH8 : (WalkMachineBounds m d phi ord )) (PreH9 : (0 < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (unsigned_last_nbits ((before + (phi ÷ ord ) )) (64)))
|--
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) ))
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (d > 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value )) (PreH8 : (WalkMachineBounds m d phi ord )) (PreH9 : (0 < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  TT && emp 
|--
  “ ((unsigned_last_nbits ((before + (phi ÷ ord ) )) (64)) = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (factor_count) (d)) )) ”
  &&  emp
).

Definition walk_return_wit_1_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (d > 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value )) (PreH8 : (WalkMachineBounds m d phi ord )) (PreH9 : (0 < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  ((unsigned_last_nbits ((before + (phi ÷ ord ) )) (64)) = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (factor_count) (d)) ))
.

Definition walk_return_wit_2 :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (d <= 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value )) (PreH8 : (WalkMachineBounds m d phi ord )) (PreH9 : (0 < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> before)
|--
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) ))
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (d <= 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value )) (PreH8 : (WalkMachineBounds m d phi ord )) (PreH9 : (0 < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  TT && emp 
|--
  “ (before = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (factor_count) (d)) )) ”
  &&  emp
).

Definition walk_return_wit_2_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (d <= 1)) (PreH2 : (i = factor_count)) (PreH3 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH4 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH5 : (0 <= i)) (PreH6 : (i <= factor_count)) (PreH7 : (WalkGlobalBounds m x_value )) (PreH8 : (WalkMachineBounds m d phi ord )) (PreH9 : (0 < ord)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )),
  (before = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (factor_count) (d)) ))
.

Definition walk_return_wit_3 :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e > (Znth (i - 0 ) pe_values 0))) (PreH2 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH4 : (0 <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH8 : (p = (Znth i pr_values 0))) (PreH9 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH10 : (WalkGlobalBounds m x_value )) (PreH11 : (WalkMachineBounds m d phi ord )) (PreH12 : (0 < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values )) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) ))
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e > (Znth (i - 0 ) pe_values 0))) (PreH2 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH4 : (0 <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH8 : (p = (Znth i pr_values 0))) (PreH9 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH10 : (WalkGlobalBounds m x_value )) (PreH11 : (WalkMachineBounds m d phi ord )) (PreH12 : (0 < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values )) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  TT && emp 
|--
  “ (current = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) ”
  &&  emp
).

Definition walk_return_wit_3_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (e > (Znth (i - 0 ) pe_values 0))) (PreH2 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH4 : (0 <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH8 : (p = (Znth i pr_values 0))) (PreH9 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH10 : (WalkGlobalBounds m x_value )) (PreH11 : (WalkMachineBounds m d phi ord )) (PreH12 : (0 < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values )) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (current = (before + (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) ))
.

Definition walk_partial_solve_wit_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (PrefixChoice pr_values pe_values x_value (i + 1 ) d phi ord )) (PreH11 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH12 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> before)
|--
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= factor_count) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value (i + 1 ) d phi ord ) ”
  &&  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value (i + 1 ) d phi ord ) ”
  &&  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) ) ”
  &&  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> before)
.

Definition walk_partial_solve_wit_2 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (WalkGlobalBounds m x_value )) (PreH6 : (WalkMachineBounds m d phi ord )) (PreH7 : (0 < ord)) (PreH8 : (ValidFactorTable m pr_values pe_values )) (PreH9 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH10 : (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) )) (PreH11 : (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ))
|--
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkBudget m before (WalkSuffix (pr_values) (pe_values) (x_value) (i) (d)) ) ”
  &&  “ (WalkPendingState pr_values pe_values m x_value i d before (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ) 1 ) ”
  &&  (((( &( "pr" ) ) + (i * sizeof(UINT64)))) # UInt64  |-> (Znth (i - 0 ) pr_values 0))
  **  (UInt64Array.missing_i ( &( "pr" ) ) i 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> (before + (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) (d)) ))
.

Definition walk_partial_solve_wit_3 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= ((Znth i pe_values 0) + 1 ))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (WalkExponentState m p e (Znth i pe_values 0) pk ph )) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (1 <= e) ”
  &&  “ (e <= ((Znth i pe_values 0) + 1 )) ”
  &&  “ (p = (Znth i pr_values 0)) ”
  &&  “ (WalkExponentState m p e (Znth i pe_values 0) pk ph ) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkPendingState pr_values pe_values m x_value i d before current e ) ”
  &&  (((( &( "pe" ) ) + (i * sizeof(UINT64)))) # UInt64  |-> (Znth (i - 0 ) pe_values 0))
  **  (UInt64Array.missing_i ( &( "pe" ) ) i 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
.

Definition walk_partial_solve_wit_4_pure :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH9 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH10 : (WalkGlobalBounds m x_value )) (PreH11 : (WalkMachineBounds m d phi ord )) (PreH12 : (0 < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values )) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "o" ) )) # UInt64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (pk <= 100000000000000) ”
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (current <= UINT64_MAX)) (PreH2 : (x_value <= UINT64_MAX)) (PreH3 : (pk <= UINT64_MAX)) (PreH4 : (ph <= UINT64_MAX)) (PreH5 : (p <= UINT64_MAX)) (PreH6 : (e <= UINT64_MAX)) (PreH7 : (ord <= UINT64_MAX)) (PreH8 : (phi <= UINT64_MAX)) (PreH9 : (d <= UINT64_MAX)) (PreH10 : (current >= 0)) (PreH11 : (x_value >= 0)) (PreH12 : (pk >= 0)) (PreH13 : (ph >= 0)) (PreH14 : (p >= 0)) (PreH15 : (e >= 0)) (PreH16 : (ord >= 0)) (PreH17 : (phi >= 0)) (PreH18 : (d >= 0)) (PreH19 : (factor_count <= INT_MAX)) (PreH20 : (i <= INT_MAX)) (PreH21 : (factor_count >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH24 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH25 : (0 <= i)) (PreH26 : (i < factor_count)) (PreH27 : (1 <= e)) (PreH28 : (e <= (Znth i pe_values 0))) (PreH29 : (p = (Znth i pr_values 0))) (PreH30 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH31 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH32 : (WalkGlobalBounds m x_value )) (PreH33 : (WalkMachineBounds m d phi ord )) (PreH34 : (0 < ord)) (PreH35 : (ValidFactorTable m pr_values pe_values )) (PreH36 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH37 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "o" ) )) # UInt64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (pk <= 100000000000000) ”
).

Definition walk_partial_solve_wit_4_pure_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (current <= UINT64_MAX)) (PreH2 : (x_value <= UINT64_MAX)) (PreH3 : (pk <= UINT64_MAX)) (PreH4 : (ph <= UINT64_MAX)) (PreH5 : (p <= UINT64_MAX)) (PreH6 : (e <= UINT64_MAX)) (PreH7 : (ord <= UINT64_MAX)) (PreH8 : (phi <= UINT64_MAX)) (PreH9 : (d <= UINT64_MAX)) (PreH10 : (current >= 0)) (PreH11 : (x_value >= 0)) (PreH12 : (pk >= 0)) (PreH13 : (ph >= 0)) (PreH14 : (p >= 0)) (PreH15 : (e >= 0)) (PreH16 : (ord >= 0)) (PreH17 : (phi >= 0)) (PreH18 : (d >= 0)) (PreH19 : (factor_count <= INT_MAX)) (PreH20 : (i <= INT_MAX)) (PreH21 : (factor_count >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH24 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH25 : (0 <= i)) (PreH26 : (i < factor_count)) (PreH27 : (1 <= e)) (PreH28 : (e <= (Znth i pe_values 0))) (PreH29 : (p = (Znth i pr_values 0))) (PreH30 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH31 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH32 : (WalkGlobalBounds m x_value )) (PreH33 : (WalkMachineBounds m d phi ord )) (PreH34 : (0 < ord)) (PreH35 : (ValidFactorTable m pr_values pe_values )) (PreH36 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH37 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "o" ) )) # UInt64  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (pk <= 100000000000000) ”
.

Definition walk_partial_solve_wit_4_aux :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH9 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH10 : (WalkGlobalBounds m x_value )) (PreH11 : (WalkMachineBounds m d phi ord )) (PreH12 : (0 < ord)) (PreH13 : (ValidFactorTable m pr_values pe_values )) (PreH14 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH15 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ ((x_value % ( pk ) ) = (x_value % ( pk ) )) ”
  &&  “ (pk = pk) ”
  &&  “ (ph = ph) ”
  &&  “ (pk <= 100000000000000) ”
  &&  “ (OrderInput (x_value % ( pk ) ) pk ph ) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (1 <= e) ”
  &&  “ (e <= (Znth i pe_values 0)) ”
  &&  “ (p = (Znth i pr_values 0)) ”
  &&  “ (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph ) ”
  &&  “ (OrderInput (x_value % ( pk ) ) pk ph ) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkPendingState pr_values pe_values m x_value i d before current e ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
.

Definition walk_partial_solve_wit_4 := walk_partial_solve_wit_4_pure -> walk_partial_solve_wit_4_aux.

Definition walk_partial_solve_wit_5_pure :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z)  (PreH1 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH2 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH4 : (0 <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= (Znth i pe_values 0))) (PreH8 : (p = (Znth i pr_values 0))) (PreH9 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH10 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "g" ) )) # UInt64  |->_)
  **  ((( &( "o" ) )) # UInt64  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (retval <= 100000000000000) ”
  &&  “ (0 <= retval) ”
  &&  “ (ord <= 100000000000000) ”
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z)  (PreH1 : (current <= UINT64_MAX)) (PreH2 : (x_value <= UINT64_MAX)) (PreH3 : (pk <= UINT64_MAX)) (PreH4 : (ph <= UINT64_MAX)) (PreH5 : (p <= UINT64_MAX)) (PreH6 : (e <= UINT64_MAX)) (PreH7 : (ord <= UINT64_MAX)) (PreH8 : (phi <= UINT64_MAX)) (PreH9 : (d <= UINT64_MAX)) (PreH10 : (retval <= UINT64_MAX)) (PreH11 : (current >= 0)) (PreH12 : (x_value >= 0)) (PreH13 : (pk >= 0)) (PreH14 : (ph >= 0)) (PreH15 : (p >= 0)) (PreH16 : (e >= 0)) (PreH17 : (ord >= 0)) (PreH18 : (phi >= 0)) (PreH19 : (d >= 0)) (PreH20 : (retval >= 0)) (PreH21 : (factor_count <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (factor_count >= INT_MIN)) (PreH24 : (i >= INT_MIN)) (PreH25 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH26 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH27 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH28 : (0 <= i)) (PreH29 : (i < factor_count)) (PreH30 : (1 <= e)) (PreH31 : (e <= (Znth i pe_values 0))) (PreH32 : (p = (Znth i pr_values 0))) (PreH33 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH34 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH35 : (WalkGlobalBounds m x_value )) (PreH36 : (WalkMachineBounds m d phi ord )) (PreH37 : (0 < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values )) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH40 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "g" ) )) # UInt64  |->_)
  **  ((( &( "o" ) )) # UInt64  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (ord <= 100000000000000) ”
  &&  “ (retval <= 100000000000000) ”
).

Definition walk_partial_solve_wit_5_pure_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z)  (PreH1 : (current <= UINT64_MAX)) (PreH2 : (x_value <= UINT64_MAX)) (PreH3 : (pk <= UINT64_MAX)) (PreH4 : (ph <= UINT64_MAX)) (PreH5 : (p <= UINT64_MAX)) (PreH6 : (e <= UINT64_MAX)) (PreH7 : (ord <= UINT64_MAX)) (PreH8 : (phi <= UINT64_MAX)) (PreH9 : (d <= UINT64_MAX)) (PreH10 : (retval <= UINT64_MAX)) (PreH11 : (current >= 0)) (PreH12 : (x_value >= 0)) (PreH13 : (pk >= 0)) (PreH14 : (ph >= 0)) (PreH15 : (p >= 0)) (PreH16 : (e >= 0)) (PreH17 : (ord >= 0)) (PreH18 : (phi >= 0)) (PreH19 : (d >= 0)) (PreH20 : (retval >= 0)) (PreH21 : (factor_count <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (factor_count >= INT_MIN)) (PreH24 : (i >= INT_MIN)) (PreH25 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH26 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH27 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH28 : (0 <= i)) (PreH29 : (i < factor_count)) (PreH30 : (1 <= e)) (PreH31 : (e <= (Znth i pe_values 0))) (PreH32 : (p = (Znth i pr_values 0))) (PreH33 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH34 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH35 : (WalkGlobalBounds m x_value )) (PreH36 : (WalkMachineBounds m d phi ord )) (PreH37 : (0 < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values )) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH40 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "g" ) )) # UInt64  |->_)
  **  ((( &( "o" ) )) # UInt64  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (ord <= 100000000000000) ”
.

Definition walk_partial_solve_wit_5_pure_split_goal_2 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z)  (PreH1 : (current <= UINT64_MAX)) (PreH2 : (x_value <= UINT64_MAX)) (PreH3 : (pk <= UINT64_MAX)) (PreH4 : (ph <= UINT64_MAX)) (PreH5 : (p <= UINT64_MAX)) (PreH6 : (e <= UINT64_MAX)) (PreH7 : (ord <= UINT64_MAX)) (PreH8 : (phi <= UINT64_MAX)) (PreH9 : (d <= UINT64_MAX)) (PreH10 : (retval <= UINT64_MAX)) (PreH11 : (current >= 0)) (PreH12 : (x_value >= 0)) (PreH13 : (pk >= 0)) (PreH14 : (ph >= 0)) (PreH15 : (p >= 0)) (PreH16 : (e >= 0)) (PreH17 : (ord >= 0)) (PreH18 : (phi >= 0)) (PreH19 : (d >= 0)) (PreH20 : (retval >= 0)) (PreH21 : (factor_count <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (factor_count >= INT_MIN)) (PreH24 : (i >= INT_MIN)) (PreH25 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH26 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH27 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH28 : (0 <= i)) (PreH29 : (i < factor_count)) (PreH30 : (1 <= e)) (PreH31 : (e <= (Znth i pe_values 0))) (PreH32 : (p = (Znth i pr_values 0))) (PreH33 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH34 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH35 : (WalkGlobalBounds m x_value )) (PreH36 : (WalkMachineBounds m d phi ord )) (PreH37 : (0 < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values )) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH40 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "g" ) )) # UInt64  |->_)
  **  ((( &( "o" ) )) # UInt64  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (retval <= 100000000000000) ”
.

Definition walk_partial_solve_wit_5_aux :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (ph: Z) (pk: Z) (retval: Z)  (PreH1 : (OrderResult (x_value % ( pk ) ) pk retval )) (PreH2 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH3 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH4 : (0 <= i)) (PreH5 : (i < factor_count)) (PreH6 : (1 <= e)) (PreH7 : (e <= (Znth i pe_values 0))) (PreH8 : (p = (Znth i pr_values 0))) (PreH9 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH10 : (OrderInput (x_value % ( pk ) ) pk ph )) (PreH11 : (WalkGlobalBounds m x_value )) (PreH12 : (WalkMachineBounds m d phi ord )) (PreH13 : (0 < ord)) (PreH14 : (ValidFactorTable m pr_values pe_values )) (PreH15 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH16 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (ord = ord) ”
  &&  “ (retval = retval) ”
  &&  “ (0 <= ord) ”
  &&  “ (ord <= 100000000000000) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 100000000000000) ”
  &&  “ (OrderResult (x_value % ( pk ) ) pk retval ) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (1 <= e) ”
  &&  “ (e <= (Znth i pe_values 0)) ”
  &&  “ (p = (Znth i pr_values 0)) ”
  &&  “ (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph ) ”
  &&  “ (OrderInput (x_value % ( pk ) ) pk ph ) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkPendingState pr_values pe_values m x_value i d before current e ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
.

Definition walk_partial_solve_wit_5 := walk_partial_solve_wit_5_pure -> walk_partial_solve_wit_5_aux.

Definition walk_partial_solve_wit_6_pure :=
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "g" ) )) # UInt64  |-> g)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  ((( &( "o" ) )) # UInt64  |-> o)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((unsigned_last_nbits ((d * pk )) (64)))) ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value (i + 1 ) (unsigned_last_nbits ((d * pk )) (64)) (unsigned_last_nbits ((phi * ph )) (64)) (unsigned_last_nbits (((ord ÷ g ) * o )) (64)) ) ”
  &&  “ (0 < (unsigned_last_nbits (((ord ÷ g ) * o )) (64))) ”
  &&  “ (WalkMachineBounds m (unsigned_last_nbits ((d * pk )) (64)) (unsigned_last_nbits ((phi * ph )) (64)) (unsigned_last_nbits (((ord ÷ g ) * o )) (64)) ) ”
) \/
(
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (current <= UINT64_MAX)) (PreH2 : (x_value <= UINT64_MAX)) (PreH3 : (o <= UINT64_MAX)) (PreH4 : (pk <= UINT64_MAX)) (PreH5 : (ph <= UINT64_MAX)) (PreH6 : (g <= UINT64_MAX)) (PreH7 : (p <= UINT64_MAX)) (PreH8 : (e <= UINT64_MAX)) (PreH9 : (ord <= UINT64_MAX)) (PreH10 : (phi <= UINT64_MAX)) (PreH11 : (d <= UINT64_MAX)) (PreH12 : (current >= 0)) (PreH13 : (x_value >= 0)) (PreH14 : (o >= 0)) (PreH15 : (pk >= 0)) (PreH16 : (ph >= 0)) (PreH17 : (g >= 0)) (PreH18 : (p >= 0)) (PreH19 : (e >= 0)) (PreH20 : (ord >= 0)) (PreH21 : (phi >= 0)) (PreH22 : (d >= 0)) (PreH23 : (factor_count <= INT_MAX)) (PreH24 : (i <= INT_MAX)) (PreH25 : (factor_count >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH28 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH29 : (0 <= i)) (PreH30 : (i < factor_count)) (PreH31 : (1 <= e)) (PreH32 : (e <= (Znth i pe_values 0))) (PreH33 : (p = (Znth i pr_values 0))) (PreH34 : (0 < g)) (PreH35 : (WalkGlobalBounds m x_value )) (PreH36 : (WalkMachineBounds m d phi ord )) (PreH37 : (0 < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values )) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH40 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH41 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH42 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH43 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH44 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH45 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "g" ) )) # UInt64  |-> g)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  ((( &( "o" ) )) # UInt64  |-> o)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (WalkMachineBounds m (unsigned_last_nbits ((d * pk )) (64)) (unsigned_last_nbits ((phi * ph )) (64)) (unsigned_last_nbits (((ord ÷ g ) * o )) (64)) ) ”
  &&  “ (0 < (unsigned_last_nbits (((ord ÷ g ) * o )) (64))) ”
  &&  “ (PrefixChoice pr_values pe_values x_value (i + 1 ) (unsigned_last_nbits ((d * pk )) (64)) (unsigned_last_nbits ((phi * ph )) (64)) (unsigned_last_nbits (((ord ÷ g ) * o )) (64)) ) ”
  &&  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((unsigned_last_nbits ((d * pk )) (64)))) ) ”
).

Definition walk_partial_solve_wit_6_pure_split_goal_1 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (current <= UINT64_MAX)) (PreH2 : (x_value <= UINT64_MAX)) (PreH3 : (o <= UINT64_MAX)) (PreH4 : (pk <= UINT64_MAX)) (PreH5 : (ph <= UINT64_MAX)) (PreH6 : (g <= UINT64_MAX)) (PreH7 : (p <= UINT64_MAX)) (PreH8 : (e <= UINT64_MAX)) (PreH9 : (ord <= UINT64_MAX)) (PreH10 : (phi <= UINT64_MAX)) (PreH11 : (d <= UINT64_MAX)) (PreH12 : (current >= 0)) (PreH13 : (x_value >= 0)) (PreH14 : (o >= 0)) (PreH15 : (pk >= 0)) (PreH16 : (ph >= 0)) (PreH17 : (g >= 0)) (PreH18 : (p >= 0)) (PreH19 : (e >= 0)) (PreH20 : (ord >= 0)) (PreH21 : (phi >= 0)) (PreH22 : (d >= 0)) (PreH23 : (factor_count <= INT_MAX)) (PreH24 : (i <= INT_MAX)) (PreH25 : (factor_count >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH28 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH29 : (0 <= i)) (PreH30 : (i < factor_count)) (PreH31 : (1 <= e)) (PreH32 : (e <= (Znth i pe_values 0))) (PreH33 : (p = (Znth i pr_values 0))) (PreH34 : (0 < g)) (PreH35 : (WalkGlobalBounds m x_value )) (PreH36 : (WalkMachineBounds m d phi ord )) (PreH37 : (0 < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values )) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH40 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH41 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH42 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH43 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH44 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH45 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "g" ) )) # UInt64  |-> g)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  ((( &( "o" ) )) # UInt64  |-> o)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (WalkMachineBounds m (unsigned_last_nbits ((d * pk )) (64)) (unsigned_last_nbits ((phi * ph )) (64)) (unsigned_last_nbits (((ord ÷ g ) * o )) (64)) ) ”
.

Definition walk_partial_solve_wit_6_pure_split_goal_2 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (current <= UINT64_MAX)) (PreH2 : (x_value <= UINT64_MAX)) (PreH3 : (o <= UINT64_MAX)) (PreH4 : (pk <= UINT64_MAX)) (PreH5 : (ph <= UINT64_MAX)) (PreH6 : (g <= UINT64_MAX)) (PreH7 : (p <= UINT64_MAX)) (PreH8 : (e <= UINT64_MAX)) (PreH9 : (ord <= UINT64_MAX)) (PreH10 : (phi <= UINT64_MAX)) (PreH11 : (d <= UINT64_MAX)) (PreH12 : (current >= 0)) (PreH13 : (x_value >= 0)) (PreH14 : (o >= 0)) (PreH15 : (pk >= 0)) (PreH16 : (ph >= 0)) (PreH17 : (g >= 0)) (PreH18 : (p >= 0)) (PreH19 : (e >= 0)) (PreH20 : (ord >= 0)) (PreH21 : (phi >= 0)) (PreH22 : (d >= 0)) (PreH23 : (factor_count <= INT_MAX)) (PreH24 : (i <= INT_MAX)) (PreH25 : (factor_count >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH28 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH29 : (0 <= i)) (PreH30 : (i < factor_count)) (PreH31 : (1 <= e)) (PreH32 : (e <= (Znth i pe_values 0))) (PreH33 : (p = (Znth i pr_values 0))) (PreH34 : (0 < g)) (PreH35 : (WalkGlobalBounds m x_value )) (PreH36 : (WalkMachineBounds m d phi ord )) (PreH37 : (0 < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values )) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH40 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH41 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH42 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH43 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH44 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH45 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "g" ) )) # UInt64  |-> g)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  ((( &( "o" ) )) # UInt64  |-> o)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (0 < (unsigned_last_nbits (((ord ÷ g ) * o )) (64))) ”
.

Definition walk_partial_solve_wit_6_pure_split_goal_3 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (current <= UINT64_MAX)) (PreH2 : (x_value <= UINT64_MAX)) (PreH3 : (o <= UINT64_MAX)) (PreH4 : (pk <= UINT64_MAX)) (PreH5 : (ph <= UINT64_MAX)) (PreH6 : (g <= UINT64_MAX)) (PreH7 : (p <= UINT64_MAX)) (PreH8 : (e <= UINT64_MAX)) (PreH9 : (ord <= UINT64_MAX)) (PreH10 : (phi <= UINT64_MAX)) (PreH11 : (d <= UINT64_MAX)) (PreH12 : (current >= 0)) (PreH13 : (x_value >= 0)) (PreH14 : (o >= 0)) (PreH15 : (pk >= 0)) (PreH16 : (ph >= 0)) (PreH17 : (g >= 0)) (PreH18 : (p >= 0)) (PreH19 : (e >= 0)) (PreH20 : (ord >= 0)) (PreH21 : (phi >= 0)) (PreH22 : (d >= 0)) (PreH23 : (factor_count <= INT_MAX)) (PreH24 : (i <= INT_MAX)) (PreH25 : (factor_count >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH28 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH29 : (0 <= i)) (PreH30 : (i < factor_count)) (PreH31 : (1 <= e)) (PreH32 : (e <= (Znth i pe_values 0))) (PreH33 : (p = (Znth i pr_values 0))) (PreH34 : (0 < g)) (PreH35 : (WalkGlobalBounds m x_value )) (PreH36 : (WalkMachineBounds m d phi ord )) (PreH37 : (0 < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values )) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH40 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH41 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH42 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH43 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH44 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH45 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "g" ) )) # UInt64  |-> g)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  ((( &( "o" ) )) # UInt64  |-> o)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (PrefixChoice pr_values pe_values x_value (i + 1 ) (unsigned_last_nbits ((d * pk )) (64)) (unsigned_last_nbits ((phi * ph )) (64)) (unsigned_last_nbits (((ord ÷ g ) * o )) (64)) ) ”
.

Definition walk_partial_solve_wit_6_pure_split_goal_4 :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (current <= UINT64_MAX)) (PreH2 : (x_value <= UINT64_MAX)) (PreH3 : (o <= UINT64_MAX)) (PreH4 : (pk <= UINT64_MAX)) (PreH5 : (ph <= UINT64_MAX)) (PreH6 : (g <= UINT64_MAX)) (PreH7 : (p <= UINT64_MAX)) (PreH8 : (e <= UINT64_MAX)) (PreH9 : (ord <= UINT64_MAX)) (PreH10 : (phi <= UINT64_MAX)) (PreH11 : (d <= UINT64_MAX)) (PreH12 : (current >= 0)) (PreH13 : (x_value >= 0)) (PreH14 : (o >= 0)) (PreH15 : (pk >= 0)) (PreH16 : (ph >= 0)) (PreH17 : (g >= 0)) (PreH18 : (p >= 0)) (PreH19 : (e >= 0)) (PreH20 : (ord >= 0)) (PreH21 : (phi >= 0)) (PreH22 : (d >= 0)) (PreH23 : (factor_count <= INT_MAX)) (PreH24 : (i <= INT_MAX)) (PreH25 : (factor_count >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH28 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH29 : (0 <= i)) (PreH30 : (i < factor_count)) (PreH31 : (1 <= e)) (PreH32 : (e <= (Znth i pe_values 0))) (PreH33 : (p = (Znth i pr_values 0))) (PreH34 : (0 < g)) (PreH35 : (WalkGlobalBounds m x_value )) (PreH36 : (WalkMachineBounds m d phi ord )) (PreH37 : (0 < ord)) (PreH38 : (ValidFactorTable m pr_values pe_values )) (PreH39 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH40 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH41 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH42 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH43 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH44 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH45 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # UInt64  |-> d)
  **  ((( &( "phi" ) )) # UInt64  |-> phi)
  **  ((( &( "ord" ) )) # UInt64  |-> ord)
  **  ((( &( "e" ) )) # UInt64  |-> e)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  ((( &( "g" ) )) # UInt64  |-> g)
  **  ((( &( "ph" ) )) # UInt64  |-> ph)
  **  ((( &( "pk" ) )) # UInt64  |-> pk)
  **  ((( &( "o" ) )) # UInt64  |-> o)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((unsigned_last_nbits ((d * pk )) (64)))) ) ”
.

Definition walk_partial_solve_wit_6_aux :=
forall (m: Z) (x_value: Z) (factor_count: Z) (before: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (i: Z) (d: Z) (phi: Z) (ord: Z) (current: Z) (e: Z) (p: Z) (g: Z) (ph: Z) (pk: Z) (o: Z)  (PreH1 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH2 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH3 : (0 <= i)) (PreH4 : (i < factor_count)) (PreH5 : (1 <= e)) (PreH6 : (e <= (Znth i pe_values 0))) (PreH7 : (p = (Znth i pr_values 0))) (PreH8 : (0 < g)) (PreH9 : (WalkGlobalBounds m x_value )) (PreH10 : (WalkMachineBounds m d phi ord )) (PreH11 : (0 < ord)) (PreH12 : (ValidFactorTable m pr_values pe_values )) (PreH13 : (PrefixChoice pr_values pe_values x_value i d phi ord )) (PreH14 : (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph )) (PreH15 : (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH16 : (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH17 : (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) )) (PreH18 : (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) )) (PreH19 : (WalkPendingState pr_values pe_values m x_value i d before current e )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
|--
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= factor_count) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m (unsigned_last_nbits ((d * pk )) (64)) (unsigned_last_nbits ((phi * ph )) (64)) (unsigned_last_nbits (((ord ÷ g ) * o )) (64)) ) ”
  &&  “ (0 < (unsigned_last_nbits (((ord ÷ g ) * o )) (64))) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value (i + 1 ) (unsigned_last_nbits ((d * pk )) (64)) (unsigned_last_nbits ((phi * ph )) (64)) (unsigned_last_nbits (((ord ÷ g ) * o )) (64)) ) ”
  &&  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((unsigned_last_nbits ((d * pk )) (64)))) ) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i < factor_count) ”
  &&  “ (1 <= e) ”
  &&  “ (e <= (Znth i pe_values 0)) ”
  &&  “ (p = (Znth i pr_values 0)) ”
  &&  “ (0 < g) ”
  &&  “ (WalkGlobalBounds m x_value ) ”
  &&  “ (WalkMachineBounds m d phi ord ) ”
  &&  “ (0 < ord) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value i d phi ord ) ”
  &&  “ (WalkExponentState m p (e + 1 ) (Znth i pe_values 0) pk ph ) ”
  &&  “ (WalkMachineBounds m (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) ) ”
  &&  “ (PrimePowerTransition x_value d phi ord p e pk ph o g (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) ) ”
  &&  “ (PrefixChoice pr_values pe_values x_value (i + 1 ) (d * pk ) (phi * ph ) ((ord ÷ g ) * o ) ) ”
  &&  “ (WalkBudget m current (WalkSuffix (pr_values) (pe_values) (x_value) ((i + 1 )) ((d * pk ))) ) ”
  &&  “ (WalkPendingState pr_values pe_values m x_value i d before current e ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x_value)
  **  ((( &( "total_" ) )) # UInt64  |-> current)
.

Definition walk_partial_solve_wit_6 := walk_partial_solve_wit_6_pure -> walk_partial_solve_wit_6_aux.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (m: Z) (x: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )),
  ((( &( "t" ) )) # UInt64  |-> m)
  **  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.undef_full ( &( "pr" ) ) 64 )
  **  (UInt64Array.undef_full ( &( "pe" ) ) 64 )
  **  ((( &( "nf" ) )) # Int  |->_)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (m: Z) (x: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )),
  ((( &( "p" ) )) # UInt64  |->_)
  **  ((( &( "t" ) )) # UInt64  |-> m)
  **  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.undef_full ( &( "pr" ) ) 64 )
  **  (UInt64Array.undef_full ( &( "pe" ) ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> 0)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_3 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((p * p ) <= remainder)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000001)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 < remainder)) (PreH14 : (remainder <= m)) (PreH15 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (p <> 0) ”
.

Definition solver_safety_wit_4 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((p * p ) <= remainder)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000001)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 < remainder)) (PreH14 : (remainder <= m)) (PreH15 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) = 0)) (PreH2 : ((p * p ) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pr" ) ) 0 (factor_count + 1 ) ((@app Z) (pr_values) (((@cons Z) (p) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_6 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (2 <= p)) (PreH7 : (p <= 10000000)) (PreH8 : (0 <= factor_count)) (PreH9 : (factor_count < 64)) (PreH10 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH11 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH12 : (0 <= exponent)) (PreH13 : (exponent <= 47)) (PreH14 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (p <> 0) ”
.

Definition solver_safety_wit_7 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (2 <= p)) (PreH7 : (p <= 10000000)) (PreH8 : (0 <= factor_count)) (PreH9 : (factor_count < 64)) (PreH10 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH11 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH12 : (0 <= exponent)) (PreH13 : (exponent <= 47)) (PreH14 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) = 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (p <> 0) ”
.

Definition solver_safety_wit_9 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) = 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  (UInt64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> (remainder ÷ p ))
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ ((factor_count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (factor_count + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> (factor_count + 1 ))
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : ((p * p ) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "p" ) )) # UInt64  |-> p)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((p * p ) > remainder)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000001)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 < remainder)) (PreH14 : (remainder <= m)) (PreH15 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder > 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pr" ) ) 0 (factor_count + 1 ) ((@app Z) (pr_values) (((@cons Z) (remainder) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder > 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pe" ) ) 0 (factor_count + 1 ) ((@app Z) (pe_values) (((@cons Z) (1) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 (factor_count + 1 ) ((@app Z) (pr_values) (((@cons Z) (remainder) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ ((factor_count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (factor_count + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder > 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pe" ) ) 0 (factor_count + 1 ) ((@app Z) (pe_values) (((@cons Z) (1) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 (factor_count + 1 ) ((@app Z) (pr_values) (((@cons Z) (remainder) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_19 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_23 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (accumulator: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (accumulator = (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH12 : (CycleAnswer m x accumulator )),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> accumulator)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (m: Z) (x: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )),
  (UInt64Array.undef_full ( &( "pr" ) ) 64 )
  **  (UInt64Array.undef_full ( &( "pe" ) ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> 0)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  EX (factor_count: Z)  (pr_values: (@list Z))  (pe_values: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= 10000001) ”
  &&  “ (0 <= factor_count) ”
  &&  “ (factor_count < 64) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 < m) ”
  &&  “ (m <= m) ”
  &&  “ (FactorMachineTrialState m 2 m pr_values pe_values ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
) \/
(
forall (m: Z) (x: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )),
  TT && emp 
|--
  “ (FactorMachineTrialState m 2 m (@nil Z) (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (m: Z) (x: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )),
  (FactorMachineTrialState m 2 m (@nil Z) (@nil Z) )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (m: Z) (x: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (m: Z) (x: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_2 :=
(
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) = 0)) (PreH2 : ((p * p ) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pe" ) ) 0 (factor_count + 1 ) ((@app Z) (pe_values) (((@cons Z) (0) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 (factor_count + 1 ) ((@app Z) (pr_values) (((@cons Z) (p) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  EX (factor_count_2: Z)  (original_remainder: Z)  (exponent: Z)  (pr_values_2: (@list Z))  (pe_values_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 10000000) ”
  &&  “ (0 <= factor_count_2) ”
  &&  “ (factor_count_2 < 64) ”
  &&  “ (((@Zlength Z) (pr_values_2)) = factor_count_2) ”
  &&  “ (((@Zlength Z) (pe_values_2)) = factor_count_2) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= 47) ”
  &&  “ (FactorMachineAtPrime m p original_remainder remainder exponent pr_values_2 pe_values_2 ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count_2 pr_values_2 )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count_2 (factor_count_2 + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count_2 + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count_2 pe_values_2 )
  **  (UInt64Array.seg ( &( "pe" ) ) factor_count_2 (factor_count_2 + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count_2 + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count_2)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
) \/
(
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) = 0)) (PreH2 : ((p * p ) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  TT && emp 
|--
  EX (original_remainder: Z) ,
  “ (((@Zlength Z) (pr_values)) = (((@Zlength Z) (pr_values)) - 0 )) ”
  &&  “ (((@Zlength Z) (pe_values)) = (((@Zlength Z) (pr_values)) - 0 )) ”
  &&  “ (p <= 10000000) ”
  &&  “ (((@Zlength Z) (pr_values)) = ((@Zlength Z) (pr_values))) ”
  &&  “ (((@Zlength Z) (pe_values)) = ((@Zlength Z) (pr_values))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 47) ”
  &&  “ (FactorMachineAtPrime m p original_remainder remainder 0 pr_values pe_values ) ”
  &&  emp
).

Definition solver_entail_wit_3 :=
(
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) = 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  (UInt64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1 ) ((@replace_Znth Z) ((factor_count - factor_count )) ((unsigned_last_nbits (((Znth (factor_count - factor_count ) ((@cons Z) (exponent) ((@nil Z))) 0) + 1 )) (64))) (((@cons Z) (exponent) ((@nil Z))))) )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  EX (factor_count_2: Z)  (original_remainder_2: Z)  (exponent_2: Z)  (pr_values_2: (@list Z))  (pe_values_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 10000000) ”
  &&  “ (0 <= factor_count_2) ”
  &&  “ (factor_count_2 < 64) ”
  &&  “ (((@Zlength Z) (pr_values_2)) = factor_count_2) ”
  &&  “ (((@Zlength Z) (pe_values_2)) = factor_count_2) ”
  &&  “ (0 <= exponent_2) ”
  &&  “ (exponent_2 <= 47) ”
  &&  “ (FactorMachineAtPrime m p original_remainder_2 (remainder ÷ p ) exponent_2 pr_values_2 pe_values_2 ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count_2 pr_values_2 )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count_2 (factor_count_2 + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count_2 + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count_2 pe_values_2 )
  **  (UInt64Array.seg ( &( "pe" ) ) factor_count_2 (factor_count_2 + 1 ) ((@cons Z) (exponent_2) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count_2 + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count_2)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
) \/
(
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) = 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  TT && emp 
|--
  EX (original_remainder_2: Z)  (exponent_2: Z) ,
  “ (((@replace_Znth Z) ((((@Zlength Z) (pr_values)) - ((@Zlength Z) (pr_values)) )) ((unsigned_last_nbits (((Znth (((@Zlength Z) (pr_values)) - ((@Zlength Z) (pr_values)) ) ((@cons Z) (exponent) ((@nil Z))) 0) + 1 )) (64))) (((@cons Z) (exponent) ((@nil Z))))) = ((@cons Z) (exponent_2) ((@nil Z)))) ”
  &&  “ (0 <= exponent_2) ”
  &&  “ (exponent_2 <= 47) ”
  &&  “ (FactorMachineAtPrime m p original_remainder_2 (remainder ÷ p ) exponent_2 pr_values pe_values ) ”
  &&  emp
).

Definition solver_entail_wit_4_1 :=
(
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> (factor_count + 1 ))
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  EX (factor_count_2: Z)  (pr_values_2: (@list Z))  (pe_values_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (2 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= 10000001) ”
  &&  “ (0 <= factor_count_2) ”
  &&  “ (factor_count_2 < 64) ”
  &&  “ (((@Zlength Z) (pr_values_2)) = factor_count_2) ”
  &&  “ (((@Zlength Z) (pe_values_2)) = factor_count_2) ”
  &&  “ (0 < remainder) ”
  &&  “ (remainder <= m) ”
  &&  “ (FactorMachineTrialState m (p + 1 ) remainder pr_values_2 pe_values_2 ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count_2 pr_values_2 )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count_2 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count_2 pe_values_2 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count_2 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count_2)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
) \/
(
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  TT && emp 
|--
  “ (FactorMachineTrialState m (p + 1 ) remainder ((@app Z) (pr_values) (((@cons Z) (p) ((@nil Z))))) ((@app Z) (pe_values) (((@cons Z) (exponent) ((@nil Z))))) ) ”
  &&  “ (remainder <= m) ”
  &&  “ (0 < remainder) ”
  &&  “ (((@Zlength Z) (((@app Z) (pe_values) (((@cons Z) (exponent) ((@nil Z))))))) = (factor_count + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (pr_values) (((@cons Z) (p) ((@nil Z))))))) = (factor_count + 1 )) ”
  &&  “ ((factor_count + 1 ) < 64) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  (FactorMachineTrialState m (p + 1 ) remainder ((@app Z) (pr_values) (((@cons Z) (p) ((@nil Z))))) ((@app Z) (pe_values) (((@cons Z) (exponent) ((@nil Z))))) )
.

Definition solver_entail_wit_4_1_split_goal_2 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  (remainder <= m)
.

Definition solver_entail_wit_4_1_split_goal_3 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  (0 < remainder)
.

Definition solver_entail_wit_4_1_split_goal_4 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  (((@Zlength Z) (((@app Z) (pe_values) (((@cons Z) (exponent) ((@nil Z))))))) = (factor_count + 1 ))
.

Definition solver_entail_wit_4_1_split_goal_5 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  (((@Zlength Z) (((@app Z) (pr_values) (((@cons Z) (p) ((@nil Z))))))) = (factor_count + 1 ))
.

Definition solver_entail_wit_4_1_split_goal_6 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  ((factor_count + 1 ) < 64)
.

Definition solver_entail_wit_4_2 :=
(
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : ((p * p ) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  EX (factor_count_2: Z)  (pr_values_2: (@list Z))  (pe_values_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (2 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= 10000001) ”
  &&  “ (0 <= factor_count_2) ”
  &&  “ (factor_count_2 < 64) ”
  &&  “ (((@Zlength Z) (pr_values_2)) = factor_count_2) ”
  &&  “ (((@Zlength Z) (pe_values_2)) = factor_count_2) ”
  &&  “ (0 < remainder) ”
  &&  “ (remainder <= m) ”
  &&  “ (FactorMachineTrialState m (p + 1 ) remainder pr_values_2 pe_values_2 ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count_2 pr_values_2 )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count_2 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count_2 pe_values_2 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count_2 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count_2)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
) \/
(
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : ((p * p ) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  TT && emp 
|--
  “ (FactorMachineTrialState m (p + 1 ) remainder pr_values pe_values ) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) <> 0)) (PreH2 : ((p * p ) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (FactorMachineTrialState m (p + 1 ) remainder pr_values pe_values )
.

Definition solver_entail_wit_5_1 :=
(
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder > 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pe" ) ) 0 (factor_count + 1 ) ((@app Z) (pe_values) (((@cons Z) (1) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 (factor_count + 1 ) ((@app Z) (pr_values) (((@cons Z) (remainder) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> (factor_count + 1 ))
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  EX (factor_count_2: Z)  (pr_values_2: (@list Z))  (pe_values_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (0 <= factor_count_2) ”
  &&  “ (factor_count_2 <= 64) ”
  &&  “ (((@Zlength Z) (pr_values_2)) = factor_count_2) ”
  &&  “ (((@Zlength Z) (pe_values_2)) = factor_count_2) ”
  &&  “ (ValidFactorTable m pr_values_2 pe_values_2 ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count_2 pr_values_2 )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count_2 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count_2 pe_values_2 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count_2 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count_2)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
) \/
(
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder > 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  TT && emp 
|--
  “ (ValidFactorTable m ((@app Z) (pr_values) (((@cons Z) (remainder) ((@nil Z))))) ((@app Z) (pe_values) (((@cons Z) (1) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (pe_values) (((@cons Z) (1) ((@nil Z))))))) = (factor_count + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (pr_values) (((@cons Z) (remainder) ((@nil Z))))))) = (factor_count + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_5_1_split_goal_1 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder > 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (ValidFactorTable m ((@app Z) (pr_values) (((@cons Z) (remainder) ((@nil Z))))) ((@app Z) (pe_values) (((@cons Z) (1) ((@nil Z))))) )
.

Definition solver_entail_wit_5_1_split_goal_2 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder > 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (((@Zlength Z) (((@app Z) (pe_values) (((@cons Z) (1) ((@nil Z))))))) = (factor_count + 1 ))
.

Definition solver_entail_wit_5_1_split_goal_3 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder > 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (((@Zlength Z) (((@app Z) (pr_values) (((@cons Z) (remainder) ((@nil Z))))))) = (factor_count + 1 ))
.

Definition solver_entail_wit_5_2 :=
(
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder <= 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  EX (factor_count_2: Z)  (pr_values_2: (@list Z))  (pe_values_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (0 <= factor_count_2) ”
  &&  “ (factor_count_2 <= 64) ”
  &&  “ (((@Zlength Z) (pr_values_2)) = factor_count_2) ”
  &&  “ (((@Zlength Z) (pe_values_2)) = factor_count_2) ”
  &&  “ (ValidFactorTable m pr_values_2 pe_values_2 ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count_2 pr_values_2 )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count_2 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count_2 pe_values_2 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count_2 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count_2)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
) \/
(
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder <= 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  TT && emp 
|--
  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  emp
).

Definition solver_entail_wit_5_2_split_goal_1 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder <= 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (ValidFactorTable m pr_values pe_values )
.

Definition solver_entail_wit_6 :=
(
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  EX (factor_count_2: Z)  (pr_values_2: (@list Z))  (pe_values_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (0 <= factor_count_2) ”
  &&  “ (factor_count_2 <= 64) ”
  &&  “ (((@Zlength Z) (pr_values_2)) = factor_count_2) ”
  &&  “ (((@Zlength Z) (pe_values_2)) = factor_count_2) ”
  &&  “ (ValidFactorTable m pr_values_2 pe_values_2 ) ”
  &&  “ (PrefixChoice pr_values_2 pe_values_2 x 0 1 1 1 ) ”
  &&  “ (0 <= (WalkSuffix (pr_values_2) (pe_values_2) (x) (0) (1))) ”
  &&  “ ((WalkSuffix (pr_values_2) (pe_values_2) (x) (0) (1)) <= m) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count_2 pr_values_2 )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count_2 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count_2 pe_values_2 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count_2 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count_2)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
) \/
(
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )),
  TT && emp 
|--
  “ ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m) ”
  &&  “ (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1))) ”
  &&  “ (PrefixChoice pr_values pe_values x 0 1 1 1 ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )),
  ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )),
  (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))
.

Definition solver_entail_wit_6_split_goal_3 :=
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )),
  (PrefixChoice pr_values pe_values x 0 1 1 1 )
.

Definition solver_entail_wit_7 :=
(
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> (0 + (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ))
|--
  EX (factor_count_2: Z)  (accumulator: Z)  (pr_values_2: (@list Z))  (pe_values_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (0 <= factor_count_2) ”
  &&  “ (factor_count_2 <= 64) ”
  &&  “ (((@Zlength Z) (pr_values_2)) = factor_count_2) ”
  &&  “ (((@Zlength Z) (pe_values_2)) = factor_count_2) ”
  &&  “ (ValidFactorTable m pr_values_2 pe_values_2 ) ”
  &&  “ (accumulator = (WalkSuffix (pr_values_2) (pe_values_2) (x) (0) (1))) ”
  &&  “ (CycleAnswer m x accumulator ) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count_2 pr_values_2 )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count_2 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count_2 pe_values_2 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count_2 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count_2)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> accumulator)
) \/
(
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  TT && emp 
|--
  “ (CycleAnswer m x (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) ”
  &&  “ ((0 + (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) = (WalkSuffix (pr_values) (pe_values) (x) (0) (1))) ”
  &&  “ ((0 + (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) = (WalkSuffix (pr_values) (pe_values) (x) (0) (1))) ”
  &&  “ ((0 + (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) = (WalkSuffix (pr_values) (pe_values) (x) (0) (1))) ”
  &&  “ ((0 + (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) = (WalkSuffix (pr_values) (pe_values) (x) (0) (1))) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  (CycleAnswer m x (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) )
.

Definition solver_entail_wit_7_split_goal_2 :=
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((0 + (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) = (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))
.

Definition solver_entail_wit_7_split_goal_3 :=
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((0 + (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) = (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))
.

Definition solver_entail_wit_7_split_goal_4 :=
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((0 + (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) = (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))
.

Definition solver_entail_wit_7_split_goal_5 :=
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((0 + (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) = (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))
.

Definition solver_return_wit_1 :=
(
forall (m: Z) (x: Z) (factor_count: Z) (accumulator: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (accumulator = (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH12 : (CycleAnswer m x accumulator )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> accumulator)
|--
  EX (factor_count_2: Z)  (base: Z)  (accumulator_2: Z) ,
  “ (Spec m x (unsigned_last_nbits ((accumulator + 1 )) (64)) ) ”
  &&  “ (0 <= factor_count_2) ”
  &&  “ (factor_count_2 <= 64) ”
  &&  (UInt64Array.seg_shape ( &( "pr" ) ) 0 factor_count_2 )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count_2 64 )
  **  (UInt64Array.seg_shape ( &( "pe" ) ) 0 factor_count_2 )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count_2 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count_2)
  **  ((( &( "x_" ) )) # UInt64  |-> base)
  **  ((( &( "total_" ) )) # UInt64  |-> accumulator_2)
) \/
(
forall (m: Z) (x: Z) (factor_count: Z) (accumulator: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (accumulator = (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH12 : (CycleAnswer m x accumulator )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
|--
  “ (Spec m x (unsigned_last_nbits ((accumulator + 1 )) (64)) ) ”
  &&  (UInt64Array.seg_shape ( &( "pr" ) ) 0 factor_count )
  **  (UInt64Array.seg_shape ( &( "pe" ) ) 0 factor_count )
).

Definition solver_return_wit_1_split_goal_1 :=
forall (m: Z) (x: Z) (factor_count: Z) (accumulator: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (accumulator = (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH12 : (CycleAnswer m x accumulator )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
|--
  “ (Spec m x (unsigned_last_nbits ((accumulator + 1 )) (64)) ) ”
.

Definition solver_return_wit_1_split_goal_spatial :=
forall (m: Z) (x: Z) (factor_count: Z) (accumulator: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (accumulator = (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH12 : (CycleAnswer m x accumulator )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
|--
  (UInt64Array.seg_shape ( &( "pr" ) ) 0 factor_count )
  **  (UInt64Array.seg_shape ( &( "pe" ) ) 0 factor_count )
.

Definition solver_partial_solve_wit_1 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) = 0)) (PreH2 : ((p * p ) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ ((remainder % ( p ) ) = 0) ”
  &&  “ ((p * p ) <= remainder) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 10000001) ”
  &&  “ (0 <= factor_count) ”
  &&  “ (factor_count < 64) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 < remainder) ”
  &&  “ (remainder <= m) ”
  &&  “ (FactorMachineTrialState m p remainder pr_values pe_values ) ”
  &&  (((( &( "pr" ) ) + (factor_count * sizeof(UINT64)))) # UInt64  |->_)
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
.

Definition solver_partial_solve_wit_2 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) = 0)) (PreH2 : ((p * p ) <= remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pr" ) ) 0 (factor_count + 1 ) ((@app Z) (pr_values) (((@cons Z) (p) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ ((remainder % ( p ) ) = 0) ”
  &&  “ ((p * p ) <= remainder) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 10000001) ”
  &&  “ (0 <= factor_count) ”
  &&  “ (factor_count < 64) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 < remainder) ”
  &&  “ (remainder <= m) ”
  &&  “ (FactorMachineTrialState m p remainder pr_values pe_values ) ”
  &&  (((( &( "pe" ) ) + (factor_count * sizeof(UINT64)))) # UInt64  |->_)
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 (factor_count + 1 ) ((@app Z) (pr_values) (((@cons Z) (p) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
.

Definition solver_partial_solve_wit_3 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) = 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ ((remainder % ( p ) ) = 0) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 10000000) ”
  &&  “ (0 <= factor_count) ”
  &&  “ (factor_count < 64) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= 47) ”
  &&  “ (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values ) ”
  &&  (((( &( "pe" ) ) + (factor_count * sizeof(UINT64)))) # UInt64  |-> (Znth (factor_count - factor_count ) ((@cons Z) (exponent) ((@nil Z))) 0))
  **  (UInt64Array.missing_i ( &( "pe" ) ) factor_count factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
.

Definition solver_partial_solve_wit_4 :=
forall (m: Z) (x: Z) (factor_count: Z) (original_remainder: Z) (remainder: Z) (exponent: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : ((remainder % ( p ) ) = 0)) (PreH2 : (2 <= m)) (PreH3 : (m <= 100000000000000)) (PreH4 : (1 <= x)) (PreH5 : (x < m)) (PreH6 : (Pre m x )) (PreH7 : (2 <= p)) (PreH8 : (p <= 10000000)) (PreH9 : (0 <= factor_count)) (PreH10 : (factor_count < 64)) (PreH11 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH12 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH13 : (0 <= exponent)) (PreH14 : (exponent <= 47)) (PreH15 : (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values )),
  (UInt64Array.seg ( &( "pe" ) ) factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ ((remainder % ( p ) ) = 0) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 10000000) ”
  &&  “ (0 <= factor_count) ”
  &&  “ (factor_count < 64) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= 47) ”
  &&  “ (FactorMachineAtPrime m p original_remainder remainder exponent pr_values pe_values ) ”
  &&  (((( &( "pe" ) ) + (factor_count * sizeof(UINT64)))) # UInt64  |->_)
  **  (UInt64Array.missing_i ( &( "pe" ) ) factor_count factor_count (factor_count + 1 ) ((@cons Z) (exponent) ((@nil Z))) )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pr" ) ) factor_count (factor_count + 1 ) ((@cons Z) (p) ((@nil Z))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
.

Definition solver_partial_solve_wit_5 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder > 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (remainder > 1) ”
  &&  “ ((p * p ) > remainder) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 10000001) ”
  &&  “ (0 <= factor_count) ”
  &&  “ (factor_count < 64) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 < remainder) ”
  &&  “ (remainder <= m) ”
  &&  “ (FactorMachineTrialState m p remainder pr_values pe_values ) ”
  &&  (((( &( "pr" ) ) + (factor_count * sizeof(UINT64)))) # UInt64  |->_)
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
.

Definition solver_partial_solve_wit_6 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z)) (p: Z)  (PreH1 : (remainder > 1)) (PreH2 : ((p * p ) > remainder)) (PreH3 : (2 <= m)) (PreH4 : (m <= 100000000000000)) (PreH5 : (1 <= x)) (PreH6 : (x < m)) (PreH7 : (Pre m x )) (PreH8 : (2 <= p)) (PreH9 : (p <= 10000001)) (PreH10 : (0 <= factor_count)) (PreH11 : (factor_count < 64)) (PreH12 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH13 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH14 : (0 < remainder)) (PreH15 : (remainder <= m)) (PreH16 : (FactorMachineTrialState m p remainder pr_values pe_values )),
  (UInt64Array.seg ( &( "pr" ) ) 0 (factor_count + 1 ) ((@app Z) (pr_values) (((@cons Z) (remainder) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
|--
  “ (remainder > 1) ”
  &&  “ ((p * p ) > remainder) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 10000001) ”
  &&  “ (0 <= factor_count) ”
  &&  “ (factor_count < 64) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 < remainder) ”
  &&  “ (remainder <= m) ”
  &&  “ (FactorMachineTrialState m p remainder pr_values pe_values ) ”
  &&  (((( &( "pe" ) ) + (factor_count * sizeof(UINT64)))) # UInt64  |->_)
  **  (UInt64Array.undef_seg ( &( "pe" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pr" ) ) 0 (factor_count + 1 ) ((@app Z) (pr_values) (((@cons Z) (remainder) ((@nil Z))))) )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) (factor_count + 1 ) 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |->_)
  **  ((( &( "total_" ) )) # UInt64  |->_)
.

Definition solver_partial_solve_wit_7_pure :=
(
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> 0)
|--
  “ (WalkBudget m 0 (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) ”
  &&  “ (WalkMachineBounds m 1 1 1 ) ”
  &&  “ (WalkGlobalBounds m x ) ”
) \/
(
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (0 <= UINT64_MAX)) (PreH2 : (remainder <= UINT64_MAX)) (PreH3 : (x <= UINT64_MAX)) (PreH4 : (m <= UINT64_MAX)) (PreH5 : (0 >= 0)) (PreH6 : (remainder >= 0)) (PreH7 : (x >= 0)) (PreH8 : (m >= 0)) (PreH9 : (factor_count <= INT_MAX)) (PreH10 : (factor_count >= INT_MIN)) (PreH11 : (2 <= m)) (PreH12 : (m <= 100000000000000)) (PreH13 : (1 <= x)) (PreH14 : (x < m)) (PreH15 : (Pre m x )) (PreH16 : (0 <= factor_count)) (PreH17 : (factor_count <= 64)) (PreH18 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH19 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH20 : (ValidFactorTable m pr_values pe_values )) (PreH21 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH22 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH23 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> 0)
|--
  “ (WalkGlobalBounds m x ) ”
  &&  “ (WalkMachineBounds m 1 1 1 ) ”
  &&  “ (WalkBudget m 0 (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) ”
).

Definition solver_partial_solve_wit_7_pure_split_goal_1 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (0 <= UINT64_MAX)) (PreH2 : (remainder <= UINT64_MAX)) (PreH3 : (x <= UINT64_MAX)) (PreH4 : (m <= UINT64_MAX)) (PreH5 : (0 >= 0)) (PreH6 : (remainder >= 0)) (PreH7 : (x >= 0)) (PreH8 : (m >= 0)) (PreH9 : (factor_count <= INT_MAX)) (PreH10 : (factor_count >= INT_MIN)) (PreH11 : (2 <= m)) (PreH12 : (m <= 100000000000000)) (PreH13 : (1 <= x)) (PreH14 : (x < m)) (PreH15 : (Pre m x )) (PreH16 : (0 <= factor_count)) (PreH17 : (factor_count <= 64)) (PreH18 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH19 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH20 : (ValidFactorTable m pr_values pe_values )) (PreH21 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH22 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH23 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> 0)
|--
  “ (WalkGlobalBounds m x ) ”
.

Definition solver_partial_solve_wit_7_pure_split_goal_2 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (0 <= UINT64_MAX)) (PreH2 : (remainder <= UINT64_MAX)) (PreH3 : (x <= UINT64_MAX)) (PreH4 : (m <= UINT64_MAX)) (PreH5 : (0 >= 0)) (PreH6 : (remainder >= 0)) (PreH7 : (x >= 0)) (PreH8 : (m >= 0)) (PreH9 : (factor_count <= INT_MAX)) (PreH10 : (factor_count >= INT_MIN)) (PreH11 : (2 <= m)) (PreH12 : (m <= 100000000000000)) (PreH13 : (1 <= x)) (PreH14 : (x < m)) (PreH15 : (Pre m x )) (PreH16 : (0 <= factor_count)) (PreH17 : (factor_count <= 64)) (PreH18 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH19 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH20 : (ValidFactorTable m pr_values pe_values )) (PreH21 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH22 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH23 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> 0)
|--
  “ (WalkMachineBounds m 1 1 1 ) ”
.

Definition solver_partial_solve_wit_7_pure_split_goal_3 :=
forall (m: Z) (x: Z) (factor_count: Z) (remainder: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (0 <= UINT64_MAX)) (PreH2 : (remainder <= UINT64_MAX)) (PreH3 : (x <= UINT64_MAX)) (PreH4 : (m <= UINT64_MAX)) (PreH5 : (0 >= 0)) (PreH6 : (remainder >= 0)) (PreH7 : (x >= 0)) (PreH8 : (m >= 0)) (PreH9 : (factor_count <= INT_MAX)) (PreH10 : (factor_count >= INT_MIN)) (PreH11 : (2 <= m)) (PreH12 : (m <= 100000000000000)) (PreH13 : (1 <= x)) (PreH14 : (x < m)) (PreH15 : (Pre m x )) (PreH16 : (0 <= factor_count)) (PreH17 : (factor_count <= 64)) (PreH18 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH19 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH20 : (ValidFactorTable m pr_values pe_values )) (PreH21 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH22 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH23 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  ((( &( "m" ) )) # UInt64  |-> m)
  **  ((( &( "x" ) )) # UInt64  |-> x)
  **  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "t" ) )) # UInt64  |-> remainder)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> 0)
|--
  “ (WalkBudget m 0 (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) ”
.

Definition solver_partial_solve_wit_7_aux :=
forall (m: Z) (x: Z) (factor_count: Z) (pr_values: (@list Z)) (pe_values: (@list Z))  (PreH1 : (2 <= m)) (PreH2 : (m <= 100000000000000)) (PreH3 : (1 <= x)) (PreH4 : (x < m)) (PreH5 : (Pre m x )) (PreH6 : (0 <= factor_count)) (PreH7 : (factor_count <= 64)) (PreH8 : (((@Zlength Z) (pr_values)) = factor_count)) (PreH9 : (((@Zlength Z) (pe_values)) = factor_count)) (PreH10 : (ValidFactorTable m pr_values pe_values )) (PreH11 : (PrefixChoice pr_values pe_values x 0 1 1 1 )) (PreH12 : (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1)))) (PreH13 : ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m)),
  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> 0)
|--
  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= factor_count) ”
  &&  “ (WalkGlobalBounds m x ) ”
  &&  “ (WalkMachineBounds m 1 1 1 ) ”
  &&  “ (0 < 1) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x 0 1 1 1 ) ”
  &&  “ (WalkBudget m 0 (WalkSuffix (pr_values) (pe_values) (x) (0) (1)) ) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 100000000000000) ”
  &&  “ (1 <= x) ”
  &&  “ (x < m) ”
  &&  “ (Pre m x ) ”
  &&  “ (0 <= factor_count) ”
  &&  “ (factor_count <= 64) ”
  &&  “ (((@Zlength Z) (pr_values)) = factor_count) ”
  &&  “ (((@Zlength Z) (pe_values)) = factor_count) ”
  &&  “ (ValidFactorTable m pr_values pe_values ) ”
  &&  “ (PrefixChoice pr_values pe_values x 0 1 1 1 ) ”
  &&  “ (0 <= (WalkSuffix (pr_values) (pe_values) (x) (0) (1))) ”
  &&  “ ((WalkSuffix (pr_values) (pe_values) (x) (0) (1)) <= m) ”
  &&  (UInt64Array.seg ( &( "pr" ) ) 0 factor_count pr_values )
  **  (UInt64Array.undef_seg ( &( "pr" ) ) factor_count 64 )
  **  (UInt64Array.seg ( &( "pe" ) ) 0 factor_count pe_values )
  **  (UInt64Array.undef_seg ( &( "pe" ) ) factor_count 64 )
  **  ((( &( "nf" ) )) # Int  |-> factor_count)
  **  ((( &( "x_" ) )) # UInt64  |-> x)
  **  ((( &( "total_" ) )) # UInt64  |-> 0)
.

Definition solver_partial_solve_wit_7 := solver_partial_solve_wit_7_pure -> solver_partial_solve_wit_7_aux.

Module Type VC_Correct.


Axiom proof_of_mulmod_safety_wit_1 : mulmod_safety_wit_1.
Axiom proof_of_mulmod_safety_wit_2 : mulmod_safety_wit_2.
Axiom proof_of_mulmod_safety_wit_3 : mulmod_safety_wit_3.
Axiom proof_of_mulmod_safety_wit_4 : mulmod_safety_wit_4.
Axiom proof_of_mulmod_safety_wit_5 : mulmod_safety_wit_5.
Axiom proof_of_mulmod_safety_wit_6 : mulmod_safety_wit_6.
Axiom proof_of_mulmod_safety_wit_7 : mulmod_safety_wit_7.
Axiom proof_of_mulmod_safety_wit_8 : mulmod_safety_wit_8.
Axiom proof_of_mulmod_safety_wit_9 : mulmod_safety_wit_9.
Axiom proof_of_mulmod_safety_wit_10 : mulmod_safety_wit_10.
Axiom proof_of_mulmod_safety_wit_11 : mulmod_safety_wit_11.
Axiom proof_of_mulmod_safety_wit_12 : mulmod_safety_wit_12.
Axiom proof_of_mulmod_safety_wit_13 : mulmod_safety_wit_13.
Axiom proof_of_mulmod_safety_wit_14 : mulmod_safety_wit_14.
Axiom proof_of_mulmod_safety_wit_15 : mulmod_safety_wit_15.
Axiom proof_of_mulmod_safety_wit_16 : mulmod_safety_wit_16.
Axiom proof_of_mulmod_safety_wit_17 : mulmod_safety_wit_17.
Axiom proof_of_mulmod_safety_wit_18 : mulmod_safety_wit_18.
Axiom proof_of_mulmod_safety_wit_19 : mulmod_safety_wit_19.
Axiom proof_of_mulmod_safety_wit_20 : mulmod_safety_wit_20.
Axiom proof_of_mulmod_safety_wit_21 : mulmod_safety_wit_21.
Axiom proof_of_mulmod_safety_wit_22 : mulmod_safety_wit_22.
Axiom proof_of_mulmod_entail_wit_1 : mulmod_entail_wit_1.
Axiom proof_of_mulmod_entail_wit_2_1 : mulmod_entail_wit_2_1.
Axiom proof_of_mulmod_entail_wit_2_2 : mulmod_entail_wit_2_2.
Axiom proof_of_mulmod_entail_wit_2_3 : mulmod_entail_wit_2_3.
Axiom proof_of_mulmod_entail_wit_2_4 : mulmod_entail_wit_2_4.
Axiom proof_of_mulmod_entail_wit_2_5 : mulmod_entail_wit_2_5.
Axiom proof_of_mulmod_entail_wit_2_6 : mulmod_entail_wit_2_6.
Axiom proof_of_mulmod_return_wit_1 : mulmod_return_wit_1.
Axiom proof_of_powmod_safety_wit_1 : powmod_safety_wit_1.
Axiom proof_of_powmod_safety_wit_2 : powmod_safety_wit_2.
Axiom proof_of_powmod_safety_wit_3 : powmod_safety_wit_3.
Axiom proof_of_powmod_safety_wit_4 : powmod_safety_wit_4.
Axiom proof_of_powmod_safety_wit_5 : powmod_safety_wit_5.
Axiom proof_of_powmod_safety_wit_6 : powmod_safety_wit_6.
Axiom proof_of_powmod_safety_wit_7 : powmod_safety_wit_7.
Axiom proof_of_powmod_safety_wit_8 : powmod_safety_wit_8.
Axiom proof_of_powmod_entail_wit_1 : powmod_entail_wit_1.
Axiom proof_of_powmod_entail_wit_2_1 : powmod_entail_wit_2_1.
Axiom proof_of_powmod_entail_wit_2_2 : powmod_entail_wit_2_2.
Axiom proof_of_powmod_return_wit_1 : powmod_return_wit_1.
Axiom proof_of_powmod_partial_solve_wit_1 : powmod_partial_solve_wit_1.
Axiom proof_of_powmod_partial_solve_wit_2 : powmod_partial_solve_wit_2.
Axiom proof_of_powmod_partial_solve_wit_3 : powmod_partial_solve_wit_3.
Axiom proof_of_gcd__safety_wit_1 : gcd__safety_wit_1.
Axiom proof_of_gcd__entail_wit_1 : gcd__entail_wit_1.
Axiom proof_of_gcd__entail_wit_2 : gcd__entail_wit_2.
Axiom proof_of_gcd__return_wit_1 : gcd__return_wit_1.
Axiom proof_of_order_safety_wit_1 : order_safety_wit_1.
Axiom proof_of_order_safety_wit_2 : order_safety_wit_2.
Axiom proof_of_order_safety_wit_3 : order_safety_wit_3.
Axiom proof_of_order_safety_wit_4 : order_safety_wit_4.
Axiom proof_of_order_safety_wit_5 : order_safety_wit_5.
Axiom proof_of_order_safety_wit_6 : order_safety_wit_6.
Axiom proof_of_order_safety_wit_7 : order_safety_wit_7.
Axiom proof_of_order_safety_wit_8 : order_safety_wit_8.
Axiom proof_of_order_safety_wit_9 : order_safety_wit_9.
Axiom proof_of_order_safety_wit_10 : order_safety_wit_10.
Axiom proof_of_order_safety_wit_11 : order_safety_wit_11.
Axiom proof_of_order_safety_wit_12 : order_safety_wit_12.
Axiom proof_of_order_safety_wit_13 : order_safety_wit_13.
Axiom proof_of_order_safety_wit_14 : order_safety_wit_14.
Axiom proof_of_order_safety_wit_15 : order_safety_wit_15.
Axiom proof_of_order_safety_wit_16 : order_safety_wit_16.
Axiom proof_of_order_safety_wit_17 : order_safety_wit_17.
Axiom proof_of_order_safety_wit_18 : order_safety_wit_18.
Axiom proof_of_order_safety_wit_19 : order_safety_wit_19.
Axiom proof_of_order_safety_wit_20 : order_safety_wit_20.
Axiom proof_of_order_safety_wit_21 : order_safety_wit_21.
Axiom proof_of_order_safety_wit_22 : order_safety_wit_22.
Axiom proof_of_order_entail_wit_1 : order_entail_wit_1.
Axiom proof_of_order_entail_wit_2 : order_entail_wit_2.
Axiom proof_of_order_entail_wit_3 : order_entail_wit_3.
Axiom proof_of_order_entail_wit_4 : order_entail_wit_4.
Axiom proof_of_order_entail_wit_5 : order_entail_wit_5.
Axiom proof_of_order_entail_wit_6_1 : order_entail_wit_6_1.
Axiom proof_of_order_entail_wit_6_2 : order_entail_wit_6_2.
Axiom proof_of_order_entail_wit_6_3 : order_entail_wit_6_3.
Axiom proof_of_order_entail_wit_7 : order_entail_wit_7.
Axiom proof_of_order_entail_wit_8 : order_entail_wit_8.
Axiom proof_of_order_return_wit_1 : order_return_wit_1.
Axiom proof_of_order_return_wit_2 : order_return_wit_2.
Axiom proof_of_order_return_wit_3 : order_return_wit_3.
Axiom proof_of_order_return_wit_4 : order_return_wit_4.
Axiom proof_of_order_partial_solve_wit_1_pure : order_partial_solve_wit_1_pure.
Axiom proof_of_order_partial_solve_wit_1 : order_partial_solve_wit_1.
Axiom proof_of_order_partial_solve_wit_2_pure : order_partial_solve_wit_2_pure.
Axiom proof_of_order_partial_solve_wit_2 : order_partial_solve_wit_2.
Axiom proof_of_walk_safety_wit_1 : walk_safety_wit_1.
Axiom proof_of_walk_safety_wit_2 : walk_safety_wit_2.
Axiom proof_of_walk_safety_wit_3 : walk_safety_wit_3.
Axiom proof_of_walk_safety_wit_4 : walk_safety_wit_4.
Axiom proof_of_walk_safety_wit_5 : walk_safety_wit_5.
Axiom proof_of_walk_safety_wit_6 : walk_safety_wit_6.
Axiom proof_of_walk_safety_wit_7 : walk_safety_wit_7.
Axiom proof_of_walk_safety_wit_8 : walk_safety_wit_8.
Axiom proof_of_walk_safety_wit_9 : walk_safety_wit_9.
Axiom proof_of_walk_safety_wit_10 : walk_safety_wit_10.
Axiom proof_of_walk_safety_wit_11 : walk_safety_wit_11.
Axiom proof_of_walk_safety_wit_12 : walk_safety_wit_12.
Axiom proof_of_walk_safety_wit_13 : walk_safety_wit_13.
Axiom proof_of_walk_safety_wit_14 : walk_safety_wit_14.
Axiom proof_of_walk_entail_wit_1 : walk_entail_wit_1.
Axiom proof_of_walk_entail_wit_2 : walk_entail_wit_2.
Axiom proof_of_walk_entail_wit_3 : walk_entail_wit_3.
Axiom proof_of_walk_entail_wit_4_1 : walk_entail_wit_4_1.
Axiom proof_of_walk_entail_wit_4_2 : walk_entail_wit_4_2.
Axiom proof_of_walk_entail_wit_5 : walk_entail_wit_5.
Axiom proof_of_walk_entail_wit_6 : walk_entail_wit_6.
Axiom proof_of_walk_return_wit_1 : walk_return_wit_1.
Axiom proof_of_walk_return_wit_2 : walk_return_wit_2.
Axiom proof_of_walk_return_wit_3 : walk_return_wit_3.
Axiom proof_of_walk_partial_solve_wit_1 : walk_partial_solve_wit_1.
Axiom proof_of_walk_partial_solve_wit_2 : walk_partial_solve_wit_2.
Axiom proof_of_walk_partial_solve_wit_3 : walk_partial_solve_wit_3.
Axiom proof_of_walk_partial_solve_wit_4_pure : walk_partial_solve_wit_4_pure.
Axiom proof_of_walk_partial_solve_wit_4 : walk_partial_solve_wit_4.
Axiom proof_of_walk_partial_solve_wit_5_pure : walk_partial_solve_wit_5_pure.
Axiom proof_of_walk_partial_solve_wit_5 : walk_partial_solve_wit_5.
Axiom proof_of_walk_partial_solve_wit_6_pure : walk_partial_solve_wit_6_pure.
Axiom proof_of_walk_partial_solve_wit_6 : walk_partial_solve_wit_6.
Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7_pure : solver_partial_solve_wit_7_pure.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.

End VC_Correct.
