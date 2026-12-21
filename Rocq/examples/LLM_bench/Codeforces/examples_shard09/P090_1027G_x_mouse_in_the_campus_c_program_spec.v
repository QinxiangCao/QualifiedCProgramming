From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P090_1027G_x_mouse_in_the_campus_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P090_1027G_x_mouse_in_the_campus_lib.
Module Export ProgramPredicates := P090_1027G_x_mouse_in_the_campus_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End solver.
Module walk.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End walk.
Module order.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End order.
Module gcd_.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End gcd_.
Module powmod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End powmod.
Module mulmod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End mulmod.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module walk.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "walk" ) ) Specs.walk.default.
End WithCEnv.
End walk.
Module order.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "order" ) ) Specs.order.default.
End WithCEnv.
End order.
Module gcd_.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gcd_" ) ) Specs.gcd_.default.
End WithCEnv.
End gcd_.
Module powmod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "powmod" ) ) Specs.powmod.default.
End WithCEnv.
End powmod.
Module mulmod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mulmod" ) ) Specs.mulmod.default.
End WithCEnv.
End mulmod.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
