From SimpleC.Verification Require Export VCPrelude.

Module Export StrlenLittleEndian := Snaive_C_Rules64.

Example strlen_endian_check :
  @LittleEndian.n_bytes_to_Z 2 (Vector.cons Z 1 1 (Vector.cons Z 2 0 (Vector.nil Z))) = 513.
Proof. reflexivity. Qed.
