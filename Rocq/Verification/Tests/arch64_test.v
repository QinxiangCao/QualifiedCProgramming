Require Import Coq.ZArith.ZArith.
Require Import Coq.Strings.String.
From SimpleC.SL Require Import SeparationLogic.
Import Vector.VectorNotations.

Local Open Scope Z_scope.

(* Arithmetic uses the selected ABI; checked lookups reject mismatched layouts. *)
Lemma ptr_add {env : CEnv} {arch : PointerModel} : forall p i,
  eval_addr_expr (RE_add_pi (RE_const p FET_ptr) i) = p + i * pointer_bytes.
Proof.
  intros. change (p + i * sizeof_front_end_type FET_ptr = p + i * pointer_bytes).
  rewrite sizeof_ptr. reflexivity.
Qed.

Module Test32.
  Import naive_C_Rules.
  Local Open Scope sac_scope.

  Goal ptr_size_Z = 4%Z.
  Proof. reflexivity. Qed.

  Goal sizeof_front_end_type FET_ptr = 4%Z.
  Proof. rewrite sizeof_ptr. reflexivity. Qed.

  Goal sizeof(PTR) = ptr_size_Z.
  Proof. reflexivity. Qed.

  Goal forall p i,
    @eval_addr_expr EmptyCEnv _ (RE_add_pi (RE_const p FET_ptr) i) = p + i * 4.
  Proof. reflexivity. Qed.

  Goal n_bytes_to_Z [1; 2]%vector = 258.
  Proof. reflexivity. Qed.
End Test32.

Module Test32Little.
  Import Snaive_C_Rules.
  Local Open Scope sac_scope.

  Goal ptr_size_Z = 4%Z.
  Proof. reflexivity. Qed.

  Goal n_bytes_to_Z [1; 2]%vector = 513.
  Proof. reflexivity. Qed.

  Goal forall p v, p # Ptr |-> v |-- p # UInt |-> v.
  Proof. intros. apply store_ptr_store_uint_32. Qed.
End Test32Little.

Module Test64Big.
  Import naive_C_Rules64.
  Local Open Scope sac_scope.

  Goal ptr_size_Z = 8%Z.
  Proof. reflexivity. Qed.

  Goal sizeof_front_end_type FET_ptr = 8%Z.
  Proof. rewrite sizeof_ptr. reflexivity. Qed.

  Goal sizeof (PTR) = 8%Z.
  Proof. reflexivity. Qed.

  Goal forall p i,
    @eval_addr_expr EmptyCEnv _ (RE_add_pi (RE_const p FET_ptr) i) = p + i * 8.
  Proof. reflexivity. Qed.

  Goal n_bytes_to_Z [1; 2]%vector = 258.
  Proof. reflexivity. Qed.

  Goal forall p v, p # Ptr |-> v |-- p # UInt64 |-> v.
  Proof. intros. apply store_ptr_store_uint64_64. Qed.

  Goal forall p v, p # Ptr |-> v |-- store_align4_n 2.
  Proof. intros. apply store_ptr_align4_64. Qed.
End Test64Big.

Module Test64Little.
  Import Snaive_C_Rules64.
  Local Open Scope sac_scope.

  Goal ptr_size_Z = 8%Z.
  Proof. reflexivity. Qed.

  Goal sizeof_front_end_type FET_ptr = 8%Z.
  Proof. rewrite sizeof_ptr. reflexivity. Qed.

  Goal sizeof (PTR) = 8%Z.
  Proof. reflexivity. Qed.

  Goal forall p i,
    @eval_addr_expr EmptyCEnv _ (RE_add_pi (RE_const p FET_ptr) i) = p + i * 8.
  Proof. reflexivity. Qed.

  Goal n_bytes_to_Z [1; 2]%vector = 513.
  Proof. reflexivity. Qed.

  Goal forall p v, p # Ptr |-> v |-- p # UInt64 |-> v.
  Proof. intros. apply store_ptr_store_uint64_64. Qed.

  Goal forall p v, p # Ptr |-> v |-- store_align_n 8%Z.
  Proof.
    intros.
    change 8%Z with ptr_size_Z.
    apply store_ptr_align.
  Qed.
End Test64Little.

Module TestCheckedLayout.
  Local Open Scope string_scope.

  (* A record with a 32-bit link at offset 4. A known field must not
     authorize access under another architecture or to another name. *)
  Definition node := COT_base (FET_struct "node").
  Definition layout32 : CEnv := {|
    layout_pointer_bytes := Some 4;
    sizeof_struct_type := fun s => if String.eqb s "node" then Some 8 else None;
    sizeof_union_type := fun _ => None;
    sizeof_enum_type := fun _ => None;
    sizeof_alias_type := fun _ => None;
    variable_address := @variable_address EmptyCEnv;
    variable_type := @variable_type EmptyCEnv;
    lookup_field_type := fun ty f =>
      match ty, f with
      | COT_base (FET_struct "node"), "next" => Some (COT_base FET_ptr)
      | _, _ => None
      end;
    lookup_field_address := fun base ty f =>
      match ty, f with
      | COT_base (FET_struct "node"), "next" => Some (base + 4)
      | _, _ => None
      end
  |}.

  Goal forall p, @field_address layout32 Arch32.pointer_model p node "next" = p + 4.
  Proof. reflexivity. Qed.

  Goal forall p, @field_address_opt layout32 Arch64.pointer_model p node "next" = None.
  Proof. reflexivity. Qed.

  Goal @eval_addr_expr_opt layout32 Arch64.pointer_model (RE_add_pi (RE_const 0 FET_ptr) 1) = None.
  Proof. reflexivity. Qed.
  Goal @field_address_opt layout32 Arch32.pointer_model 0 node "missing" = None.
  Proof. reflexivity. Qed.
  Goal @field_address_opt EmptyCEnv Arch32.pointer_model 0 node "next" = None.
  Proof. reflexivity. Qed.
  Goal @field_address layout32 Arch32.pointer_model 7 node "missing" = 7.
  Proof. reflexivity. Qed.
End TestCheckedLayout.
