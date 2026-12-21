From Stdlib Require Import ZArith Bool List.
From Corelib Require Import RelationClasses Morphisms.
From Stdlib Require Import Psatz String Permutation.

From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From compcert.lib Require Import Integers.
From SimpleC.SL Require Import CArch.


Definition NULL : Z := 0.
Definition addr: Type := Z.

Inductive front_end_type: Type :=
  | FET_struct (x: string): front_end_type
  | FET_union (x: string): front_end_type
  | FET_enum (x: string): front_end_type
  | FET_alias (x: string): front_end_type
  | FET_bool: front_end_type
  | FET_int: front_end_type
  | FET_char : front_end_type
  | FET_int64 : front_end_type
  | FET_short : front_end_type
  | FET_uint: front_end_type
  | FET_uchar : front_end_type
  | FET_uint64 : front_end_type
  | FET_int128 : front_end_type
  | FET_uint128 : front_end_type
  | FET_ushort : front_end_type
  | FET_float : front_end_type
  | FET_double : front_end_type
  | FET_long_double : front_end_type
  | FET_ptr: front_end_type.

Inductive rvalue_expr: Type :=
  | RE_const (p: addr) (t: front_end_type): rvalue_expr
  | RE_add_pi (p: rvalue_expr) (i: Z): rvalue_expr
  | RE_sub_pi (p: rvalue_expr) (i: Z): rvalue_expr
  | RE_addr_of (p: lvalue_expr): rvalue_expr
with lvalue_expr: Type :=
  | LE_var (x: string): lvalue_expr
  | LE_arrow_field (p: rvalue_expr) (s: string): lvalue_expr
  | LE_array_subst (p: lvalue_expr) (i: Z): lvalue_expr
  | LE_dot_field (p: lvalue_expr) (s: string): lvalue_expr.

(**
  [front_end_type] describes a single C object.  Address expressions also need
  to remember array layers so that subscripting can recover the element size.
  Keeping that information in a separate type avoids making the store
  predicates accept arrays as scalar values.
*)
Inductive c_object_type : Type :=
  | COT_base (ty : front_end_type) : c_object_type
  | COT_array (elem : c_object_type) (length : Z) : c_object_type.

Definition array_element_type (ty : c_object_type) : c_object_type :=
  match ty with
  | COT_array elem _ => elem
  | COT_base _ => ty
  end.

Definition layout_bind {A B} (x : option A) (f : A -> option B) : option B :=
  match x with Some a => f a | None => None end.

Fixpoint rvalue_expr_type_checked_with_layout
    (vt : string -> c_object_type)
    (ft : c_object_type -> string -> option c_object_type)
    (R : rvalue_expr) : option c_object_type :=
  match R with
  | RE_const _ ty => Some (COT_base ty)
  | RE_add_pi p _ | RE_sub_pi p _ => rvalue_expr_type_checked_with_layout vt ft p
  | RE_addr_of p => lvalue_expr_type_checked_with_layout vt ft p
  end
with lvalue_expr_type_checked_with_layout
    (vt : string -> c_object_type)
    (ft : c_object_type -> string -> option c_object_type)
    (L : lvalue_expr) : option c_object_type :=
  match L with
  | LE_var x => Some (vt x)
  | LE_arrow_field p s =>
      layout_bind (rvalue_expr_type_checked_with_layout vt ft p) (fun t => ft t s)
  | LE_array_subst p _ =>
      layout_bind (lvalue_expr_type_checked_with_layout vt ft p) (fun t => Some (array_element_type t))
  | LE_dot_field p s =>
      layout_bind (lvalue_expr_type_checked_with_layout vt ft p) (fun t => ft t s)
  end.

Fixpoint sizeof_c_object_type_checked_with_layout (sb : front_end_type -> option Z)
    (ty : c_object_type) : option Z :=
  match ty with
  | COT_base base => sb base
  | COT_array elem n =>
      layout_bind (sizeof_c_object_type_checked_with_layout sb elem) (fun z => Some (n * z))
  end.

Section Eval.
Context (sb : front_end_type -> option Z) (va : string -> addr)
        (vt : string -> c_object_type)
        (ft : c_object_type -> string -> option c_object_type)
        (fa : addr -> c_object_type -> string -> option addr).

Fixpoint eval_addr_expr_checked_with_layout (R : rvalue_expr) : option addr :=
  match R with
  | RE_const p _ => Some p
  | RE_add_pi p i =>
      layout_bind (eval_addr_expr_checked_with_layout p) (fun a =>
      layout_bind (rvalue_expr_type_checked_with_layout vt ft p) (fun t =>
      layout_bind (sizeof_c_object_type_checked_with_layout sb t) (fun n => Some (a + i * n))))
  | RE_sub_pi p i =>
      layout_bind (eval_addr_expr_checked_with_layout p) (fun a =>
      layout_bind (rvalue_expr_type_checked_with_layout vt ft p) (fun t =>
      layout_bind (sizeof_c_object_type_checked_with_layout sb t) (fun n => Some (a - i * n))))
  | RE_addr_of p => eval_lvalue_expr_checked_with_layout p
  end
with eval_lvalue_expr_checked_with_layout (L : lvalue_expr) : option addr :=
  match L with
  | LE_var x => Some (va x)
  | LE_arrow_field p s =>
      layout_bind (eval_addr_expr_checked_with_layout p) (fun a =>
      layout_bind (rvalue_expr_type_checked_with_layout vt ft p) (fun t => fa a t s))
  | LE_array_subst p i =>
      layout_bind (eval_lvalue_expr_checked_with_layout p) (fun a =>
      layout_bind (lvalue_expr_type_checked_with_layout vt ft p) (fun t =>
      layout_bind (sizeof_c_object_type_checked_with_layout sb (array_element_type t))
                  (fun n => Some (a + i * n))))
  | LE_dot_field p s =>
      layout_bind (eval_lvalue_expr_checked_with_layout p) (fun a =>
      layout_bind (lvalue_expr_type_checked_with_layout vt ft p) (fun t => fa a t s))
  end.
End Eval.

Local Set Typeclasses Unique Instances.
Class CEnv := {
  layout_pointer_bytes : option Z;
  sizeof_struct_type : string -> option Z;
  sizeof_union_type : string -> option Z;
  sizeof_enum_type : string -> option Z;
  sizeof_alias_type : string -> option Z;
  variable_address : string -> addr;
  variable_type : string -> c_object_type;
  lookup_field_type : c_object_type -> string -> option c_object_type;
  lookup_field_address : addr -> c_object_type -> string -> option addr
}.

Local Unset Typeclasses Unique Instances.

Module Type CTypeLayoutFragmentSig.
  Parameter sizeof_struct_type : string -> option Z.
  Parameter sizeof_union_type : string -> option Z.
  Parameter sizeof_enum_type : string -> option Z.
  Parameter sizeof_alias_type : string -> option Z.
  Parameter field_type : c_object_type -> string -> option c_object_type.
  Parameter field_offset : c_object_type -> string -> option Z.
End CTypeLayoutFragmentSig.

Definition merge_option {A : Type} (x y : option A) : option A :=
  match x with
  | Some _ => x
  | None => y
  end.

Definition sizeof_layout_lookup (lookup : string -> option Z) := lookup.
Definition field_type_lookup
    (lookup : c_object_type -> string -> option c_object_type) := lookup.
Definition field_address_lookup
    (lookup : c_object_type -> string -> option Z)
    (base : addr) (ty : c_object_type) (field : string) : option addr :=
  layout_bind (lookup ty field) (fun offset => Some (base + offset)).

Module EmptyCTypeLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (_ : string) : option Z := None.
  Definition sizeof_union_type (_ : string) : option Z := None.
  Definition sizeof_enum_type (_ : string) : option Z := None.
  Definition sizeof_alias_type (_ : string) : option Z := None.
  Definition field_type (_ : c_object_type) (_ : string)
    : option c_object_type := None.
  Definition field_offset (_ : c_object_type) (_ : string) : option Z := None.
End EmptyCTypeLayoutFragment.

#[export] Instance EmptyCEnv : CEnv | 10000 := {|
  layout_pointer_bytes := None;
  sizeof_struct_type := sizeof_layout_lookup EmptyCTypeLayoutFragment.sizeof_struct_type;
  sizeof_union_type := sizeof_layout_lookup EmptyCTypeLayoutFragment.sizeof_union_type;
  sizeof_enum_type := sizeof_layout_lookup EmptyCTypeLayoutFragment.sizeof_enum_type;
  sizeof_alias_type := sizeof_layout_lookup EmptyCTypeLayoutFragment.sizeof_alias_type;
  variable_address := fun _ => 0;
  variable_type := fun _ => COT_base FET_int;
  lookup_field_type := field_type_lookup EmptyCTypeLayoutFragment.field_type;
  lookup_field_address := field_address_lookup EmptyCTypeLayoutFragment.field_offset;
|}.

Module MergeCTypeLayoutFragment
    (Left Right : CTypeLayoutFragmentSig) <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    merge_option (Left.sizeof_struct_type name) (Right.sizeof_struct_type name).

  Definition sizeof_union_type (name : string) : option Z :=
    merge_option (Left.sizeof_union_type name) (Right.sizeof_union_type name).

  Definition sizeof_enum_type (name : string) : option Z :=
    merge_option (Left.sizeof_enum_type name) (Right.sizeof_enum_type name).

  Definition sizeof_alias_type (name : string) : option Z :=
    merge_option (Left.sizeof_alias_type name) (Right.sizeof_alias_type name).

  Definition field_type (record_type : c_object_type) (field : string)
      : option c_object_type :=
    merge_option (Left.field_type record_type field)
      (Right.field_type record_type field).

  Definition field_offset (record_type : c_object_type) (field : string)
      : option Z :=
    merge_option (Left.field_offset record_type field)
      (Right.field_offset record_type field).
End MergeCTypeLayoutFragment.

Definition check_layout {A} `{CEnv} {arch : PointerModel} (q : option A) :=
  match layout_pointer_bytes with
  | Some w => if Z.eqb w pointer_bytes then q else None
  | None => None
  end.

Definition field_type_opt `{CEnv} {arch : PointerModel} t f :=
  check_layout (lookup_field_type t f).
Definition field_address_opt `{CEnv} {arch : PointerModel} p t f :=
  layout_bind (field_type_opt t f) (fun _ => lookup_field_address p t f).

Definition sizeof_front_end_type_opt `{CEnv} {arch : PointerModel} (ty : front_end_type) : option Z :=
  match ty with
  | FET_struct x => check_layout (sizeof_struct_type x)
  | FET_union x => check_layout (sizeof_union_type x)
  | FET_enum x => check_layout (sizeof_enum_type x)
  | FET_alias x => check_layout (sizeof_alias_type x)
  | FET_bool => Some 1
  | FET_int => Some 4
  | FET_char => Some 1
  | FET_int64 => Some 8
  | FET_short => Some 2
  | FET_uint => Some 4
  | FET_uchar => Some 1
  | FET_uint64 => Some 8
  | FET_int128 => Some 16
  | FET_uint128 => Some 16
  | FET_ushort => Some 2
  | FET_float => Some 4
  | FET_double => Some 8
  | FET_long_double => Some 16
  | FET_ptr => match layout_pointer_bytes with
               | None => Some pointer_bytes (* no record layout, e.g. scalar-only Rules *)
               | Some _ => check_layout (Some pointer_bytes)
               end
  end.

Definition sizeof_c_object_type_opt `{CEnv} {arch : PointerModel} (ty : c_object_type) : option Z :=
  sizeof_c_object_type_checked_with_layout sizeof_front_end_type_opt ty.

Definition rvalue_expr_type_opt `{CEnv} {arch : PointerModel} : rvalue_expr -> option c_object_type :=
  rvalue_expr_type_checked_with_layout variable_type field_type_opt.

Definition lvalue_expr_type_opt `{CEnv} {arch : PointerModel} : lvalue_expr -> option c_object_type :=
  lvalue_expr_type_checked_with_layout variable_type field_type_opt.

Definition eval_lvalue_expr_opt `{CEnv} {arch : PointerModel} : lvalue_expr -> option addr :=
  eval_lvalue_expr_checked_with_layout sizeof_front_end_type_opt variable_address
    variable_type field_type_opt field_address_opt.

Definition eval_addr_expr_opt `{CEnv} {arch : PointerModel} : rvalue_expr -> option addr :=
  eval_addr_expr_checked_with_layout sizeof_front_end_type_opt variable_address
    variable_type field_type_opt field_address_opt.

(* The frontend validates field names. Specs can use the ordinary operations
   in an abstract environment; layout validation uses the *_opt queries above.
   Keep the fallback local to each lookup, including inside nested expressions. *)
Definition sizeof_front_end_type `{CEnv} {arch : PointerModel} (ty : front_end_type) : Z :=
  match ty with
  | FET_ptr => pointer_bytes
  | _ => match sizeof_front_end_type_opt ty with Some n => n | None => 0 end
  end.

Definition field_type `{CEnv} {arch : PointerModel} t s :=
  match field_type_opt t s with Some ty => ty | None => t end.

Definition field_address `{CEnv} {arch : PointerModel} p t s :=
  match field_address_opt p t s with Some a => a | None => p end.

Fixpoint rvalue_expr_type_with_layout
    (variable_type : string -> c_object_type)
    (field_type : c_object_type -> string -> c_object_type)
    (R : rvalue_expr) : c_object_type :=
  match R with
  | RE_const _ ty => COT_base ty
  | RE_add_pi p _ => rvalue_expr_type_with_layout variable_type field_type p
  | RE_sub_pi p _ => rvalue_expr_type_with_layout variable_type field_type p
  | RE_addr_of p => lvalue_expr_type_with_layout variable_type field_type p
  end
with lvalue_expr_type_with_layout
    (variable_type : string -> c_object_type)
    (field_type : c_object_type -> string -> c_object_type)
    (L : lvalue_expr) : c_object_type :=
  match L with
  | LE_var x => variable_type x
  | LE_arrow_field p field =>
      field_type
        (rvalue_expr_type_with_layout variable_type field_type p)
        field
  | LE_array_subst p _ =>
      array_element_type
        (lvalue_expr_type_with_layout variable_type field_type p)
  | LE_dot_field p field =>
      field_type
        (lvalue_expr_type_with_layout variable_type field_type p)
        field
  end.

Fixpoint sizeof_c_object_type_with_layout
    (sizeof_base : front_end_type -> Z)
    (ty : c_object_type) : Z :=
  match ty with
  | COT_base base => sizeof_base base
  | COT_array elem length =>
      length * sizeof_c_object_type_with_layout sizeof_base elem
  end.

Fixpoint eval_addr_expr_with_layout
    (sizeof_base : front_end_type -> Z)
    (variable_address : string -> addr)
    (variable_type : string -> c_object_type)
    (field_type : c_object_type -> string -> c_object_type)
    (field_address : addr -> c_object_type -> string -> addr)
    (R : rvalue_expr) : addr :=
  match R with
  | RE_const p _ => p
  | RE_add_pi p i =>
      eval_addr_expr_with_layout sizeof_base variable_address variable_type
        field_type field_address p +
      i * sizeof_c_object_type_with_layout sizeof_base
            (rvalue_expr_type_with_layout variable_type field_type p)
  | RE_sub_pi p i =>
      eval_addr_expr_with_layout sizeof_base variable_address variable_type
        field_type field_address p -
      i * sizeof_c_object_type_with_layout sizeof_base
            (rvalue_expr_type_with_layout variable_type field_type p)
  | RE_addr_of p =>
      eval_lvalue_expr_with_layout sizeof_base variable_address variable_type
        field_type field_address p
  end
with eval_lvalue_expr_with_layout
    (sizeof_base : front_end_type -> Z)
    (variable_address : string -> addr)
    (variable_type : string -> c_object_type)
    (field_type : c_object_type -> string -> c_object_type)
    (field_address : addr -> c_object_type -> string -> addr)
    (L : lvalue_expr) : addr :=
  match L with
  | LE_var x => variable_address x
  | LE_arrow_field p field =>
      field_address
        (eval_addr_expr_with_layout sizeof_base variable_address variable_type
          field_type field_address p)
        (rvalue_expr_type_with_layout variable_type field_type p)
        field
  | LE_array_subst p i =>
      eval_lvalue_expr_with_layout sizeof_base variable_address variable_type
        field_type field_address p +
      i * sizeof_c_object_type_with_layout sizeof_base
            (array_element_type
              (lvalue_expr_type_with_layout variable_type field_type p))
  | LE_dot_field p field =>
      field_address
        (eval_lvalue_expr_with_layout sizeof_base variable_address variable_type
          field_type field_address p)
        (lvalue_expr_type_with_layout variable_type field_type p)
        field
  end.

Definition sizeof_c_object_type `{CEnv} {arch : PointerModel} (ty : c_object_type) : Z :=
  sizeof_c_object_type_with_layout sizeof_front_end_type ty.

Definition rvalue_expr_type `{CEnv} {arch : PointerModel} : rvalue_expr -> c_object_type :=
  rvalue_expr_type_with_layout variable_type field_type.

Definition lvalue_expr_type `{CEnv} {arch : PointerModel} : lvalue_expr -> c_object_type :=
  lvalue_expr_type_with_layout variable_type field_type.

Definition eval_lvalue_expr `{CEnv} {arch : PointerModel} : lvalue_expr -> addr :=
  eval_lvalue_expr_with_layout sizeof_front_end_type variable_address
    variable_type field_type field_address.

Definition eval_addr_expr `{CEnv} {arch : PointerModel} : rvalue_expr -> addr :=
  eval_addr_expr_with_layout sizeof_front_end_type variable_address
    variable_type field_type field_address.

Lemma eval_addr_expr_spec `{CEnv} {arch : PointerModel} : forall R,
  eval_addr_expr R =
  eval_addr_expr_with_layout sizeof_front_end_type
    variable_address variable_type field_type field_address R.
Proof. reflexivity. Qed.

Declare Custom Entry addr_expr_entry.
Declare Custom Entry lvalue_expr_entry.
Declare Custom Entry rvalue_expr_entry.

Inductive struct_or_union : Type := Struct | Union.

Inductive composite_definition : Type :=
  | Composite (name: string) (su: struct_or_union) (fields: list (string * front_end_type)).

(** it is used to parse the term inside a &( ... ) context *)
Ltac get_lvalue_expr x :=
  match type of x with
  | string => constr:(LE_var x)
  | lvalue_expr => constr:(x)
  end.

Notation "( x )" := x
  (in custom lvalue_expr_entry at level 0,
   x custom rvalue_expr_entry at level 99).

Notation "x" := x
  (in custom lvalue_expr_entry at level 0,
   x constr at level 0).

Notation "( x )" := x
  (in custom rvalue_expr_entry at level 0,
   x constr at level 99).

Notation "x" := x
  (in custom rvalue_expr_entry at level 0,
   x constr at level 0).

Coercion LE_var: string >-> lvalue_expr.

Notation "p '.ₛ' s" := (LE_dot_field p s)
  (in custom lvalue_expr_entry at level 47,
   p custom lvalue_expr_entry,
   left associativity).

Notation "p '[' i ']'" := (LE_array_subst p i)
  (in custom lvalue_expr_entry at level 47,
   p custom lvalue_expr_entry,
   i constr,
   left associativity).

Notation "p '->ₛ' s" := (LE_arrow_field p s)
  (in custom lvalue_expr_entry at level 46,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p + i" := (RE_add_pi p i)
  (in custom rvalue_expr_entry at level 49,
   p custom rvalue_expr_entry,
   i constr,
   left associativity).

Notation "p - i" := (RE_sub_pi p i)
  (in custom rvalue_expr_entry at level 49,
   p custom rvalue_expr_entry,
   i constr,
   left associativity).

Notation "p # 'INT'" := (RE_const p FET_int)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'BOOL'" := (RE_const p FET_bool)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).
  
Notation "p # 'CHAR'" := (RE_const p FET_char)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'INT64'" := (RE_const p FET_int64)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'SHORT'" := (RE_const p FET_short)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'UINT'" := (RE_const p FET_uint)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).
  
Notation "p # 'UCHAR'" := (RE_const p FET_uchar)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'UINT64'" := (RE_const p FET_uint64)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'INT128'" := (RE_const p FET_int128)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'UINT128'" := (RE_const p FET_uint128)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'USHORT'" := (RE_const p FET_ushort)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'FLOAT'" := (RE_const p FET_float)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'DOUBLE'" := (RE_const p FET_double)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'LONGDOUBLE'" := (RE_const p FET_long_double)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'PTR'" := (RE_const p FET_ptr)
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'struct' s" := (RE_const p (FET_struct s))
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # s" := (RE_const p (FET_alias s))
  (in custom rvalue_expr_entry at level 40,
   p custom rvalue_expr_entry,
   no associativity).

Notation "p # 'INT'" := (RE_const p FET_int)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'BOOL'" := (RE_const p FET_bool)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'CHAR'" := (RE_const p FET_char)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'INT64'" := (RE_const p FET_int64)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'SHORT'" := (RE_const p FET_short)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'UINT'" := (RE_const p FET_uint)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).
  
Notation "p # 'UCHAR'" := (RE_const p FET_uchar)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'UINT64'" := (RE_const p FET_uint64)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'INT128'" := (RE_const p FET_int128)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'UINT128'" := (RE_const p FET_uint128)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'USHORT'" := (RE_const p FET_ushort)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'FLOAT'" := (RE_const p FET_float)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'DOUBLE'" := (RE_const p FET_double)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'LONGDOUBLE'" := (RE_const p FET_long_double)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).
   
Notation "p # 'PTR'" := (RE_const p FET_ptr)
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # 'struct' s" := (RE_const p (FET_struct s))
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "p # s" := (RE_const p (FET_alias s))
  (in custom lvalue_expr_entry at level 40,
   p custom lvalue_expr_entry,
   no associativity).

Notation "&( x )" := (RE_addr_of x)
  (in custom rvalue_expr_entry at level 20,
   x custom lvalue_expr_entry at level 99,
   only printing).

Notation "&( x )" :=
  (ltac:(let x' := get_lvalue_expr x in exact (RE_addr_of x')))
  (in custom rvalue_expr_entry at level 20,
   x custom lvalue_expr_entry at level 99,
   only parsing).

Notation "&( x )" := (RE_addr_of x)
  (in custom lvalue_expr_entry at level 20,
   x custom lvalue_expr_entry at level 99,
   only printing).

Notation "&( x )" :=
  (ltac:(let x' := get_lvalue_expr x in exact (RE_addr_of x')))
  (in custom lvalue_expr_entry at level 20,
   x custom lvalue_expr_entry at level 99,
   only parsing).

Notation "&( x )" := (eval_addr_expr (RE_addr_of x))
  (at level 0,
   x custom lvalue_expr_entry at level 99,
   only printing).

Notation "&( x )" :=
  (ltac:(let x' := get_lvalue_expr x in
         exact (eval_addr_expr (RE_addr_of x'))))
  (at level 0,
   x custom lvalue_expr_entry at level 99,
   only parsing).

(*
Notation "&( s )" := (RE_addr_of (LE_var s))
  (in custom rvalue_expr_entry at level 30,
   s constr,
   no associativity).

Notation "&( s )" := (RE_addr_of (LE_var s))
  (in custom lvalue_expr_entry at level 30,
   s constr,
   no associativity).
*)
Lemma eval_addr_expr_const `{CEnv} {arch : PointerModel} : forall p ty,
  eval_addr_expr (RE_const p ty) = p.
Proof.
  intros; rewrite eval_addr_expr_spec; reflexivity.
Qed.

Lemma eval_addr_expr_add_pi `{CEnv} {arch : PointerModel} : forall p i,
  eval_addr_expr (RE_add_pi p i) =
  eval_addr_expr p + i * sizeof_c_object_type (rvalue_expr_type p).
Proof.
  intros; repeat rewrite eval_addr_expr_spec; reflexivity.
Qed.

Lemma eval_addr_expr_sub_pi `{CEnv} {arch : PointerModel} : forall p i,
  eval_addr_expr (RE_sub_pi p i) =
  eval_addr_expr p - i * sizeof_c_object_type (rvalue_expr_type p).
Proof.
  intros; repeat rewrite eval_addr_expr_spec; reflexivity.
Qed.

Lemma eval_addr_expr_addr_of `{CEnv} {arch : PointerModel} : forall p,
  eval_addr_expr (RE_addr_of p) = eval_lvalue_expr p.
Proof.
  intros; rewrite eval_addr_expr_spec; reflexivity.
Qed.

Lemma eval_lvalue_expr_var `{CEnv} {arch : PointerModel} : forall x,
  eval_lvalue_expr (LE_var x) = variable_address x.
Proof. reflexivity. Qed.

Lemma eval_lvalue_expr_arrow_field `{CEnv} {arch : PointerModel} : forall p field,
  eval_lvalue_expr (LE_arrow_field p field) =
  field_address (eval_addr_expr p) (rvalue_expr_type p) field.
Proof.
  intros; unfold eval_lvalue_expr, eval_addr_expr; cbn;
  reflexivity.
Qed.

Lemma eval_lvalue_expr_array_subst `{CEnv} {arch : PointerModel} : forall p i,
  eval_lvalue_expr (LE_array_subst p i) =
  eval_lvalue_expr p +
  i * sizeof_c_object_type (array_element_type (lvalue_expr_type p)).
Proof. reflexivity. Qed.

Lemma eval_lvalue_expr_dot_field `{CEnv} {arch : PointerModel} : forall p field,
  eval_lvalue_expr (LE_dot_field p field) =
  field_address (eval_lvalue_expr p) (lvalue_expr_type p) field.
Proof. reflexivity. Qed.

Definition rvalue_expr_equiv `{CEnv} {arch : PointerModel} (x y : rvalue_expr) : Prop :=
  eval_addr_expr x = eval_addr_expr y /\
  rvalue_expr_type x = rvalue_expr_type y.

Definition lvalue_expr_equiv `{CEnv} {arch : PointerModel} (x y : lvalue_expr) : Prop :=
  eval_lvalue_expr x = eval_lvalue_expr y /\
  lvalue_expr_type x = lvalue_expr_type y.

#[export] Instance rvalue_expr_equiv_equiv `{CEnv} {arch : PointerModel} :
  Equivalence rvalue_expr_equiv.
Proof. split; unfold Reflexive, Symmetric, Transitive, rvalue_expr_equiv;
  intuition congruence. Qed.

#[export] Instance lvalue_expr_equiv_equiv `{CEnv} {arch : PointerModel} :
  Equivalence lvalue_expr_equiv.
Proof. split; unfold Reflexive, Symmetric, Transitive, lvalue_expr_equiv;
  intuition congruence. Qed.

#[export] Instance eval_addr_expr_congr `{CEnv} {arch : PointerModel} :
  Proper (rvalue_expr_equiv ==> eq) eval_addr_expr.
Proof. intros x y [H _]; exact H. Qed.

#[export] Instance LE_arrow_field_congr `{CEnv} {arch : PointerModel} :
  Proper (rvalue_expr_equiv ==> eq ==> lvalue_expr_equiv) LE_arrow_field.
Proof.
  intros x y [Haddr Htype] field field' Hfield; subst field'.
  split.
  - repeat rewrite eval_lvalue_expr_arrow_field; now rewrite Haddr, Htype.
  - change (field_type (rvalue_expr_type x) field =
      field_type (rvalue_expr_type y) field).
    now rewrite Htype.
Qed.

#[export] Instance LE_array_subst_congr `{CEnv} {arch : PointerModel} :
  Proper (lvalue_expr_equiv ==> eq ==> lvalue_expr_equiv) LE_array_subst.
Proof.
  intros x y [Haddr Htype] i i' Hi; subst i'.
  split.
  - repeat rewrite eval_lvalue_expr_array_subst; now rewrite Haddr, Htype.
  - change (array_element_type (lvalue_expr_type x) =
      array_element_type (lvalue_expr_type y)).
    now rewrite Htype.
Qed.

#[export] Instance LE_dot_field_congr `{CEnv} {arch : PointerModel} :
  Proper (lvalue_expr_equiv ==> eq ==> lvalue_expr_equiv) LE_dot_field.
Proof.
  intros x y [Haddr Htype] field field' Hfield; subst field'.
  split.
  - repeat rewrite eval_lvalue_expr_dot_field; now rewrite Haddr, Htype.
  - change (field_type (lvalue_expr_type x) field =
      field_type (lvalue_expr_type y) field).
    now rewrite Htype.
Qed.

#[export] Instance RE_add_pi_congr `{CEnv} {arch : PointerModel} :
  Proper (rvalue_expr_equiv ==> eq ==> rvalue_expr_equiv) RE_add_pi.
Proof.
  intros x y [Haddr Htype] i i' Hi; subst i'.
  split.
  - repeat rewrite eval_addr_expr_add_pi; now rewrite Haddr, Htype.
  - exact Htype.
Qed.

#[export] Instance RE_sub_pi_congr `{CEnv} {arch : PointerModel} :
  Proper (rvalue_expr_equiv ==> eq ==> rvalue_expr_equiv) RE_sub_pi.
Proof.
  intros x y [Haddr Htype] i i' Hi; subst i'.
  split.
  - repeat rewrite eval_addr_expr_sub_pi; now rewrite Haddr, Htype.
  - exact Htype.
Qed.

#[export] Instance RE_addr_of_congr `{CEnv} {arch : PointerModel} :
  Proper (lvalue_expr_equiv ==> rvalue_expr_equiv) RE_addr_of.
Proof.
  intros x y [Haddr Htype].
  split.
  - repeat rewrite eval_addr_expr_addr_of; exact Haddr.
  - exact Htype.
Qed.

Lemma sizeof_bool `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_bool = 1.
Proof. reflexivity. Qed.

Lemma sizeof_int `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_int = 4.
Proof. reflexivity. Qed.

Lemma sizeof_char `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_char = 1.
Proof. reflexivity. Qed.

Lemma sizeof_int64 `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_int64 = 8.
Proof. reflexivity. Qed.

Lemma sizeof_short `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_short = 2.
Proof. reflexivity. Qed.

Lemma sizeof_uint `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_uint = 4.
Proof. reflexivity. Qed.

Lemma sizeof_uchar `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_uchar = 1.
Proof. reflexivity. Qed.

Lemma sizeof_uint64 `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_uint64 = 8.
Proof. reflexivity. Qed.

Lemma sizeof_int128 `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_int128 = 16.
Proof. reflexivity. Qed.

Lemma sizeof_uint128 `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_uint128 = 16.
Proof. reflexivity. Qed.

Lemma sizeof_ushort `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_ushort = 2.
Proof. reflexivity. Qed.

Lemma sizeof_float `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_float = 4.
Proof. reflexivity. Qed.

Lemma sizeof_double `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_double = 8.
Proof. reflexivity. Qed.

Lemma sizeof_long_double `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_long_double = 16.
Proof. reflexivity. Qed.

Lemma sizeof_ptr `{CEnv} {arch : PointerModel}: sizeof_front_end_type FET_ptr = pointer_bytes.
Proof. reflexivity. Qed.

Notation "'sizeof' ( 'INT' )" := 4
  (at level 1).

Notation "'sizeof' ( 'BOOL' )" := 1
  (at level 1).

Notation "'sizeof' ( 'CHAR' )" := 1
  (at level 1).

Notation "'sizeof' ( 'INT64' )" := 8
  (at level 1).

Notation "'sizeof' ( 'SHORT' )" := 2
  (at level 1).

Notation "'sizeof' ( 'UINT' )" := 4
  (at level 1).

Notation "'sizeof' ( 'UCHAR' )" := 1
  (at level 1).

Notation "'sizeof' ( 'UINT64' )" := 8
  (at level 1).

Notation "'sizeof' ( 'INT128' )" := 16
  (at level 1).

Notation "'sizeof' ( 'UINT128' )" := 16
  (at level 1).

Notation "'sizeof' ( 'USHORT' )" := 2
  (at level 1).

Notation "'sizeof' ( 'FLOAT' )" := 4
  (at level 1).

Notation "'sizeof' ( 'DOUBLE' )" := 8
  (at level 1).

Notation "'sizeof' ( 'LONGDOUBLE' )" := 16
  (at level 1).

Notation "'sizeof' ( 'struct' s )" := (sizeof_front_end_type (FET_struct s))
  (at level 1).

Notation "'sizeof' ( 'union' s )" := (sizeof_front_end_type (FET_union s))
  (at level 1).

Notation "'sizeof' ( s )" := (sizeof_front_end_type (FET_alias s))
  (at level 1).

Lemma eval_addr `{CEnv} {arch : PointerModel} R t :
  eval_addr_expr (RE_const (eval_addr_expr R) t) = eval_addr_expr R.
Proof. reflexivity. Qed.

Lemma addr_of_array_subst `{CEnv} {arch : PointerModel} L x :
  eval_addr_expr (RE_addr_of (LE_array_subst L x)) =
  eval_addr_expr (RE_addr_of L) +
  x * sizeof_c_object_type (array_element_type (lvalue_expr_type L)).
Proof. reflexivity. Qed.

Lemma addr_of_array_subst' `{CEnv} {arch : PointerModel} L x :
  eval_addr_expr (RE_addr_of (LE_array_subst L x)) =
  eval_addr_expr (RE_addr_of L) +
  sizeof_c_object_type (array_element_type (lvalue_expr_type L)) * x.
Proof. cbn. now rewrite Z.mul_comm. Qed.

Lemma const_array_pi `{CEnv} {arch : PointerModel} p x t :
  eval_addr_expr (RE_add_pi (RE_const p t) x) =
  p + x * sizeof_front_end_type t.
Proof. reflexivity. Qed.

Lemma const_array_pi' `{CEnv} {arch : PointerModel} p x t :
  eval_addr_expr (RE_add_pi (RE_const p t) x) =
  p + sizeof_front_end_type t * x.
Proof. cbn. now rewrite Z.mul_comm. Qed.

Lemma addr_of_arrow_field `{CEnv} {arch : PointerModel} L field :
  eval_addr_expr (RE_addr_of (LE_dot_field L field)) =
  eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of L) field)).
Proof. reflexivity. Qed.

Ltac const_array_simpl :=
  match goal with
  | |- context [eval_addr_expr (RE_addr_of (LE_arrow_field
      (RE_const (Z.add ?p (Z.mul ?i (sizeof_front_end_type (FET_alias ?name))))
      (FET_alias ?name)) ?field_name))] =>
      rewrite <- (const_array_pi p i (FET_alias name))
  | |- context [eval_addr_expr (RE_addr_of (LE_arrow_field
      (RE_const (Z.add ?p (Z.mul (sizeof_front_end_type (FET_alias ?name)) ?i))
      (FET_alias ?name)) ?field_name))] =>
      rewrite <- (const_array_pi' p i (FET_alias name))
  end.
Ltac csimpl :=
  repeat progress
    rewrite ?eval_addr at 1;
    rewrite ?addr_of_array_subst at 1;
    rewrite ?addr_of_array_subst' at 1;
    rewrite ?addr_of_arrow_field at 1;
    try const_array_simpl.

Lemma RE_add_pi_inv_l : forall x y i,
  RE_add_pi x i = RE_add_pi y i -> x = y.
Proof. intros; now injection H. Qed.

Lemma RE_add_pi_inv_r : forall x a b,
  RE_add_pi x a = RE_add_pi x b -> a = b.
Proof. intros; now injection H. Qed.

Lemma RE_sub_pi_inv_l : forall x y i,
  RE_sub_pi x i = RE_sub_pi y i -> x = y.
Proof. intros; now injection H. Qed.

Lemma RE_sub_pi_inv_r : forall x a b,
  RE_sub_pi x a = RE_sub_pi x b -> a = b.
Proof. intros; now injection H. Qed.

Module TestNotations.
#[local] Existing Instance Arch32.pointer_model.

Module TestEnv.
  Definition test_sizeof_alias_type (n : string) : option Z :=
    if String.eqb n "TaskCB" then Some 16
    else if String.eqb n "LOS_TaskCB" then Some 16
    else if String.eqb n "LOS_DL_LIST" then Some 8
    else if String.eqb n "Empty" then Some 0 else None.

  Definition test_variable_address (name : string) : addr :=
    if String.eqb name "g_TaskCB" then 4096 else 1.
  Definition test_variable_type (name : string) : c_object_type :=
    if String.eqb name "g_TaskCB"
    then COT_array (COT_base (FET_alias "TaskCB")) 32
    else COT_base (FET_alias "LOS_TaskCB").

  Definition test_field (record : c_object_type) (field : string) :
      option (c_object_type * Z) :=
    match record with
    | COT_base (FET_alias name) =>
        if orb (String.eqb name "TaskCB") (String.eqb name "LOS_TaskCB") then
          if String.eqb field "pend_list" then Some (COT_base (FET_alias "LOS_DL_LIST"), 8)
          else if String.eqb field "readWriteCnt" then Some (COT_array (COT_base FET_int) 2, 4)
          else None
        else if andb (String.eqb name "LOS_DL_LIST") (String.eqb field "pstPrev")
          then Some (COT_base FET_ptr, 0) else None
    | _ => None
    end.
End TestEnv.

#[local] Instance TestCEnv : CEnv := {
  layout_pointer_bytes := Some 4;
  sizeof_struct_type := fun _ => None;
  sizeof_union_type := fun _ => None;
  sizeof_enum_type := fun _ => None;
  sizeof_alias_type := TestEnv.test_sizeof_alias_type;
  variable_address := TestEnv.test_variable_address;
  variable_type := TestEnv.test_variable_type;
  lookup_field_type := fun t f => option_map fst (TestEnv.test_field t f);
  lookup_field_address := field_address_lookup (fun t f =>
    if String.eqb f "missing_type" then Some 0 else option_map snd (TestEnv.test_field t f))
}.

Local Open Scope string.
Local Open Scope Z_scope.
Goal sizeof_front_end_type (FET_alias "Empty") = 0.
Proof. reflexivity. Qed.
Goal sizeof_front_end_type_opt (FET_struct "unknown") = None.
Proof. reflexivity. Qed.
Goal field_address_opt 1 (COT_base (FET_alias "TaskCB")) "missing_type" = None.
Proof. reflexivity. Qed.
Goal &(1 # "TaskCB" ->ₛ "pend_lst") = 1.
Proof. reflexivity. Qed.
Goal &(1 # "TaskCB" ->ₛ "pend_list" .ₛ "missing") = 9.
Proof. reflexivity. Qed.
Goal &(0 # "LOS_DL_LIST" ->ₛ "pstPrev") = 0.
Proof. reflexivity. Qed.

Module WrongABI.
#[local] Existing Instance Arch64.pointer_model | 0.
Goal sizeof_front_end_type_opt (FET_alias "TaskCB") = None.
Proof. reflexivity. Qed.
Goal field_address_opt 1 (COT_base (FET_alias "TaskCB")) "pend_list" = None.
Proof. reflexivity. Qed.
Goal sizeof_front_end_type_opt FET_ptr = None.
Proof. reflexivity. Qed.
Goal sizeof_front_end_type FET_ptr = 8.
Proof. reflexivity. Qed.
End WrongABI.

Goal forall p,
  &(p # "TaskCB" ->ₛ "pend_list") = p + 8.
Proof. intros; cbn; lia. Qed.

Goal forall p i,
  &(p # "TaskCB" ->ₛ "readWriteCnt" [i]) = p + 4 + i * 4.
Proof. intros; cbn; lia. Qed.

Goal forall (p: addr),
  &(&(p # "TaskCB" ->ₛ "pend_list") ->ₛ "pstPrev") =
  &(p # "TaskCB" ->ₛ "pend_list" .ₛ "pstPrev").
Proof.
  intros. csimpl. reflexivity.
Qed.

Goal forall (q: addr),
  &(q # "TaskCB" ->ₛ "pend_list" .ₛ "pstPrev") =
  &(&(q # "TaskCB" ->ₛ "pend_list") ->ₛ "pstPrev").
Proof.
  intros.
  csimpl.
  reflexivity.
Qed.

Goal forall (p: addr),
  let q := (p + 10 * sizeof ("TaskCB"))%Z in
  &(q # "TaskCB" ->ₛ "pend_list") =
  &((p # "TaskCB" + 10) ->ₛ "pend_list").
Proof.
  intros.
  subst q.
  csimpl.
  reflexivity.
Qed.

Goal forall (p: addr),
  let q := (p + sizeof ("TaskCB") * 10)%Z in
  &(q # "TaskCB" ->ₛ "pend_list") =
  &((p # "TaskCB" + 10) ->ₛ "pend_list").
Proof.
  intros.
  subst q.
  csimpl.
  reflexivity.
Qed.

Goal forall (p q: addr),
  &(q # "TaskCB" ->ₛ "pend_list") =
  &((p # "TaskCB" + 10) ->ₛ "pend_list") ->
  q = (p + sizeof ("TaskCB") * 10)%Z.
Proof.
  intros p q H.
  cbn in H |- *.
  lia.
Qed.

Goal
  let q := eval_addr_expr (RE_addr_of ("x")) in
  &(q # "LOS_TaskCB" ->ₛ "pend_list") =
  &(&("x") ->ₛ "pend_list").
Proof.
  intros; subst q.
  csimpl.
  reflexivity.
Qed.

End TestNotations.
