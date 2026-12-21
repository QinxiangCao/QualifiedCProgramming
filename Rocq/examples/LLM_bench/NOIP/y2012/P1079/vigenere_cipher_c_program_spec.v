From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1079 Require Export vigenere_cipher_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1079.vigenere_cipher_lib.
Module Export ProgramPredicates := vigenere_cipher_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module vigenere_decrypt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (ks: (@list Z)),
ALL (cs: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as key_len), ((_ as n), ((_ as key), ((_ as cipher), (_ as plain))))) =>
  (“ (1 <= key_len) ”
  &&  “ (key_len <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (ks)) = key_len) ”
  &&  “ (((@Zlength Z) (cs)) = n) ”
  &&  “ (Letters ks ) ”
  &&  “ (Letters cs ) ”
  &&  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.undef_full plain n )))
  (fun '((_ as key_len), ((_ as n), ((_ as key), ((_ as cipher), (_ as plain))))) (_ : unit) =>
  (EX (ps: (@list Z)) ,
  “ (VigenerePlaintext ks cs ps ) ”
  &&  (IntArray.full key key_len ks )
  **  (IntArray.full cipher n cs )
  **  (IntArray.full plain n ps )))
  F.
End WithCEnv.
End vigenere_decrypt.
End Specs.

Module FnPtrSpec.
Module vigenere_decrypt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "vigenere_decrypt" ) ) Specs.vigenere_decrypt.default.
End WithCEnv.
End vigenere_decrypt.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
