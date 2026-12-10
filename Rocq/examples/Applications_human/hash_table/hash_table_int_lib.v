From Stdlib Require Import ZArith.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.

Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope Z_scope.

(* A slot carries a sign-extended C int and owns no pointed-to memory. *)
Definition ht_int_slot (slot value : Z) : Assertion :=
  “ slot = value /\ INT_MIN <= value <= INT_MAX ” && emp.

Definition ht_int_map (h : Z) (m : mapping Z Z) : Assertion :=
  ht_store_map ht_int_slot ht_int_slot (@eq Z) h m.

(* The callback folds the two 32-bit halves of the slot with XOR. *)
Definition ht_int_key_hash (key : Z) : Z :=
  Z.lxor (unsigned_last_nbits key 32)
         (Z.shiftr (unsigned_last_nbits key 64) 32).
