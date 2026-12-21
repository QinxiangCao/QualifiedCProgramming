(** Constructive defaults used by generated polymorphic specifications.
    [Znth] keeps its explicit default argument: this interface only supplies
    a value when a specification quantifies an [Inhabited] dictionary. *)
From Stdlib Require Import ZArith Bool Lists.List Strings.String Strings.Ascii.

Set Universe Polymorphism.

Class Inhabited (A : Type) : Type := { inhabitant : A }.
Arguments inhabitant {A} {_}.

#[global] Instance inhabited_unit@{u} : Inhabited@{u} unit := {| inhabitant := tt |}.
#[global] Instance inhabited_bool@{u} : Inhabited@{u} bool := {| inhabitant := false |}.
#[global] Instance inhabited_nat@{u} : Inhabited@{u} nat := {| inhabitant := O |}.
#[global] Instance inhabited_N@{u} : Inhabited@{u} N := {| inhabitant := 0%N |}.
#[global] Instance inhabited_Z@{u} : Inhabited@{u} Z := {| inhabitant := 0%Z |}.
#[global] Instance inhabited_positive@{u} : Inhabited@{u} positive := {| inhabitant := 1%positive |}.
#[global] Instance inhabited_ascii@{u} : Inhabited@{u} ascii :=
  {| inhabitant := ascii_of_nat 0 |}.
#[global] Instance inhabited_string@{u} : Inhabited@{u} string :=
  {| inhabitant := EmptyString |}.

(* Empty containers do not require a default for their element type. *)
#[global] Instance inhabited_list (A : Type) : Inhabited (list A) :=
  {| inhabitant := nil |}.
#[global] Instance inhabited_option (A : Type) : Inhabited (option A) :=
  {| inhabitant := None |}.
#[global] Instance inhabited_prod {A B : Type} `{Inhabited A} `{Inhabited B}
    : Inhabited (A * B) := {| inhabitant := (inhabitant, inhabitant) |}.
#[global] Instance inhabited_sum {A B : Type} `{Inhabited A}
    : Inhabited (A + B) := {| inhabitant := inl inhabitant |}.
#[global] Instance inhabited_arrow {A B : Type} `{Inhabited B}
    : Inhabited (A -> B) := {| inhabitant := fun _ => inhabitant |}.
