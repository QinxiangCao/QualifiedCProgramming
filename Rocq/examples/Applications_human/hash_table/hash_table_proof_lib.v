From SimpleC.EE.Applications_human.hash_table Require Import hash_table_c_program.
From SimpleC.SL Require Import CArch CNotation.

(* The implementation and its public header describe the same record layout.
   Keep this bridge private to the implementation proof. *)
Lemma hash_table_header_field_address {arch : PointerModel} : forall p name field,
  @eval_addr_expr hash_table_c_program.ProgramCEnv arch
    (RE_addr_of (LE_arrow_field (RE_const p (FET_struct name)) field)) =
  @eval_addr_expr hash_table_h_program.ProgramCEnv arch
    (RE_addr_of (LE_arrow_field (RE_const p (FET_struct name)) field)).
Proof. reflexivity. Qed.
