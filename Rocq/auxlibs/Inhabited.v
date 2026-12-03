From Coq Require Import ZArith.ZArith Lists.List Strings.String.

Class Inhabited A := inhabitant : A.

#[export] Instance nat_inhabited : Inhabited nat := O.
#[export] Instance N_inhabited : Inhabited N := 0%N.
#[export] Instance Z_inhabited : Inhabited Z := 0%Z.
#[export] Instance positive_inhabited : Inhabited positive := 1%positive.
#[export] Instance bool_inhabited : Inhabited bool := false.
#[export] Instance unit_inhabited : Inhabited unit := tt.
#[export] Instance string_inhabited : Inhabited string := EmptyString.
#[export] Instance Prop_inhabited : Inhabited Prop := False.

#[export] Instance list_inhabited {A : Type} : Inhabited (list A) := nil.
#[export] Instance option_inhabited {A : Type} : Inhabited (option A) := None.

#[export] Instance prod_inhabited {A B : Type}
    {HA : Inhabited A} {HB : Inhabited B} : Inhabited (A * B) :=
  (HA, HB).

#[export] Instance fun_inhabited {A B : Type}
    {HB : Inhabited B} : Inhabited (A -> B) :=
  fun _ => HB.
