From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1071 Require Export p1071_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2009.P1071.p1071_lib.
Module Export ProgramPredicates := p1071_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module decode_message.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (cipher_letters: (@list Z)),
ALL (plain_letters: (@list Z)),
ALL (message_letters: (@list Z)),
ALL (original_output: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as training_size), ((_ as message_size), ((_ as known_cipher), ((_ as known_plain), ((_ as message), (_ as decoded)))))) =>
  (“ (1 <= training_size) ”
  &&  “ (training_size <= 100) ”
  &&  “ (1 <= message_size) ”
  &&  “ (message_size <= 100) ”
  &&  “ (((@Zlength Z) (cipher_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (plain_letters)) = training_size) ”
  &&  “ (((@Zlength Z) (message_letters)) = message_size) ”
  &&  “ (((@Zlength Z) (original_output)) = message_size) ”
  &&  “ (Uppercase cipher_letters ) ”
  &&  “ (Uppercase plain_letters ) ”
  &&  “ (Uppercase message_letters ) ”
  &&  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters )
  **  (IntArray.full decoded message_size original_output )))
  (fun '((_ as training_size), ((_ as message_size), ((_ as known_cipher), ((_ as known_plain), ((_ as message), (_ as decoded)))))) retval =>
(orp
  (EX (output_values: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (ValidTraining cipher_letters plain_letters ) ”
  &&  “ (((@Zlength Z) (output_values)) = message_size) ”
  &&  “ (DecodedPrefix cipher_letters plain_letters message_letters output_values message_size ) ”
  &&  (IntArray.full decoded message_size output_values )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters ))
  (“ (retval = 0) ”
  &&  “ ~((ValidTraining cipher_letters plain_letters )) ”
  &&  (IntArray.full decoded message_size original_output )
  **  (IntArray.full known_cipher training_size cipher_letters )
  **  (IntArray.full known_plain training_size plain_letters )
  **  (IntArray.full message message_size message_letters ))))
  F.
End WithCEnv.
End decode_message.
End Specs.

Module FnPtrSpec.
Module decode_message.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "decode_message" ) ) Specs.decode_message.default.
End WithCEnv.
End decode_message.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
