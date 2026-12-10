(* Regression: check the public rule modules, not just CArch implementations. *)
From Stdlib Require Import ZArith.
From SimpleC.SL Require Import SeparationLogic.
Import Vector.VectorNotations.
Open Scope Z_scope.

(* The generator uses these two compatibility aliases for 32-bit targets. *)
Module ImportBigAlias.
  Import naive_C_Rules.
End ImportBigAlias.
Module ImportLittleAlias.
  Import Snaive_C_Rules.
End ImportLittleAlias.

Example naive_C_Rules_decode :
  naive_C_Rules.n_bytes_to_Z [1; 2]%vector = 258.
Proof. reflexivity. Qed.

Example naive_C_Rules_encode :
  naive_C_Rules.Z_to_n_bytes 258 2 = [1; 2]%vector.
Proof. reflexivity. Qed.

Example naive_C_Rules_pointer_width : naive_C_Rules.ptr_size = 4%nat.
Proof. reflexivity. Qed.

Example naive_C_Rules32_decode :
  naive_C_Rules32.n_bytes_to_Z [1; 2]%vector = 258.
Proof. reflexivity. Qed.

Example naive_C_Rules32_encode :
  naive_C_Rules32.Z_to_n_bytes 258 2 = [1; 2]%vector.
Proof. reflexivity. Qed.

Example naive_C_Rules32_pointer_width : naive_C_Rules32.ptr_size = 4%nat.
Proof. reflexivity. Qed.

Example naive_C_Rules64_decode :
  naive_C_Rules64.n_bytes_to_Z [1; 2]%vector = 258.
Proof. reflexivity. Qed.

Example naive_C_Rules64_encode :
  naive_C_Rules64.Z_to_n_bytes 258 2 = [1; 2]%vector.
Proof. reflexivity. Qed.

Example naive_C_Rules64_pointer_width : naive_C_Rules64.ptr_size = 8%nat.
Proof. reflexivity. Qed.

Example Snaive_C_Rules_decode :
  Snaive_C_Rules.n_bytes_to_Z [1; 2]%vector = 513.
Proof. reflexivity. Qed.

Example Snaive_C_Rules_encode :
  Snaive_C_Rules.Z_to_n_bytes 258 2 = [2; 1]%vector.
Proof. reflexivity. Qed.

Example Snaive_C_Rules_pointer_width : Snaive_C_Rules.ptr_size = 4%nat.
Proof. reflexivity. Qed.

Example Snaive_C_Rules32_decode :
  Snaive_C_Rules32.n_bytes_to_Z [1; 2]%vector = 513.
Proof. reflexivity. Qed.

Example Snaive_C_Rules32_encode :
  Snaive_C_Rules32.Z_to_n_bytes 258 2 = [2; 1]%vector.
Proof. reflexivity. Qed.

Example Snaive_C_Rules32_pointer_width : Snaive_C_Rules32.ptr_size = 4%nat.
Proof. reflexivity. Qed.

Example Snaive_C_Rules64_decode :
  Snaive_C_Rules64.n_bytes_to_Z [1; 2]%vector = 513.
Proof. reflexivity. Qed.

Example Snaive_C_Rules64_encode :
  Snaive_C_Rules64.Z_to_n_bytes 258 2 = [2; 1]%vector.
Proof. reflexivity. Qed.

Example Snaive_C_Rules64_pointer_width : Snaive_C_Rules64.ptr_size = 8%nat.
Proof. reflexivity. Qed.
