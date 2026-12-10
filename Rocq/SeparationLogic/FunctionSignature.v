From Stdlib Require Import ZArith List.
From SimpleC.Common Require Import CTypes.
From SimpleC.CoreLang Require Import CTypes.
From SimpleC.SL Require Import FloatLib.
Import ListNotations.

Definition ParamSig : Type := list SimpleCtype.
Definition FuncSig : Type := (ParamSig * SimpleCtype)%type.

(* Aggregate parameters carry the address of their callee-owned object. *)
Definition ParamType (t : SimpleCtype) : Type :=
  match t with
  | CT_basic CT_float => fp32
  | CT_basic CT_double => fp64
  | CT_basic CT_long_double => fp128
  | _ => Z
  end.

Definition RetType (t : SimpleCtype) : Type :=
  match t with
  | CT_basic CT_void => unit
  | _ => ParamType t
  end.

Fixpoint ParamTuple (ts : ParamSig) : Type :=
  match ts with
  | nil => unit
  | t :: nil => ParamType t
  | t :: ts' => (ParamType t * ParamTuple ts')%type
  end.

Goal ParamTuple [CT_pointer (CT_basic CT_float); CT_basic CT_double;
                 CT_basic CT_float] = (Z * (fp64 * fp32))%type.
Proof. reflexivity. Qed.

Goal RetType (CT_basic CT_long_double) = fp128.
Proof. reflexivity. Qed.
