From Stdlib Require Import ZArith Bool List String Psatz.
From SimpleC.SL Require Import SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac_scope.
Local Open Scope string.

Definition string_literal_strategy1 :=
  forall (addr : Z) (s : string) (LitMap : (string -> Z)),
    TT &&
    (“ (addr = (LitMap s)) ”) &&
    emp **
    ((GlobalStrings LitMap))
    |--
    (
    TT &&
    emp **
    ((GlobalStrings_missing LitMap (@cons string s (@nil string))))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((store_stringLit addr s))
    ).

Definition string_literal_strategy3 :=
  forall (addr : Z) (s : string) (LitMap : (string -> Z)) (l : (@list string)),
    TT &&
    (“ (StringNotIn s l) ”) &&
    (“ (addr = (LitMap s)) ”) &&
    emp **
    ((GlobalStrings_missing LitMap l))
    |--
    (
    TT &&
    (“ (StringNotIn s l) ”) &&
    emp **
    ((GlobalStrings_missing LitMap (@cons string s l)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((store_stringLit addr s))
    ).

Definition string_literal_strategy5 :=
  forall (i : Z) (s : string) (addr : Z),
    TT &&
    (“ (0 <= i) ”) &&
    (“ (i < ((StringLength s) + 1)) ”) &&
    emp **
    ((store_stringLit addr s))
    |--
    (
    TT &&
    (“ (valid_stringLit s) ”) &&
    emp **
    ((CharArray.full addr ((StringLength s) + 1) (StringToList s ((StringLength s) + 1))))
    ) ** (
    ALL (v : Z),
      TT &&
      emp **
      ((poly_store FET_char (addr + (i * sizeof(CHAR))) v)) -*
      TT &&
      emp **
      ((poly_store FET_char (addr + (i * sizeof(CHAR))) v))
      ).

Definition string_literal_strategy6 :=
  forall (addr : Z) (s1 : string),
    TT &&
    emp **
    ((store_stringLit addr s1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (s2 : string),
      TT &&
      (“ (s1 = s2) ”) &&
      emp -*
      TT &&
      emp **
      ((store_stringLit addr s2))
      ).

Definition string_literal_strategy7 :=
  forall (addr : Z) (s : string) (LitMap : (string -> Z)),
    TT &&
    (“ (addr = (LitMap s)) ”) &&
    emp **
    ((GlobalStrings LitMap)) **
    ((store_stringLit addr s))
    |--
    (
    TT &&
    emp **
    ((store_stringLit addr s)) **
    ((GlobalStrings_missing LitMap (@cons string s (@nil string))))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition string_literal_strategy8 :=
  forall (i : Z) (zs : (@list Z)) (addr : Z),
    TT &&
    (“ (0 <= i) ”) &&
    (“ (i < ((string_length zs) + 1)) ”) &&
    emp **
    ((store_string addr zs))
    |--
    (
    TT &&
    (“ (valid_string zs) ”) &&
    emp **
    ((CharArray.full addr ((string_length zs) + 1) (c_string zs)))
    ) ** (
    ALL (v : Z),
      TT &&
      emp **
      ((poly_store FET_char (addr + (i * sizeof(CHAR))) v)) -*
      TT &&
      emp **
      ((poly_store FET_char (addr + (i * sizeof(CHAR))) v))
      ).

Definition string_literal_strategy9 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (s : string),
    TT &&
    emp -*
    TT &&
    (“ (StringNotIn s (@nil string)) ”) &&
    emp
    ).

Definition string_literal_strategy10 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (tail : (@list string)) (s : string) (head : string),
    TT &&
    (“ (s <> head) ”) &&
    (“ (StringNotIn s tail) ”) &&
    emp -*
    TT &&
    (“ (StringNotIn s (@cons string head tail)) ”) &&
    emp
    ).

Definition string_literal_strategy17 :=
  forall (addr : Z) (zs1 : (@list Z)),
    TT &&
    emp **
    ((store_string addr zs1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (zs2 : (@list Z)),
      TT &&
      (“ (zs1 = zs2) ”) &&
      emp -*
      TT &&
      emp **
      ((store_string addr zs2))
      ).

Definition string_literal_strategy2 :=
  forall (LitMap : (string -> Z)) (s : string),
    TT &&
    emp **
    ((GlobalStrings_missing LitMap (@cons string s (@nil string)))) **
    ((store_stringLit (LitMap s) s))
    |--
    (
    TT &&
    emp **
    ((GlobalStrings LitMap))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition string_literal_strategy12 :=
  forall (s : string),
    TT &&
    (“ (StringLookup s (@nil string)) ”) &&
    emp
    |--
    (
    TT &&
    (“ (StringNotIn s (@nil string)) ”) &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition string_literal_strategy13 :=
  forall (s : string) (head : string) (tail : (@list string)),
    TT &&
    (“ (StringLookup s (@cons string head tail)) ”) &&
    (“ (s <> head) ”) &&
    emp
    |--
    (
    TT &&
    (“ (StringLookup s (@cons string head tail)) ”) &&
    (“ (StringLookup s tail) ”) &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition string_literal_strategy14 :=
  forall (s : string) (head : string) (tail : (@list string)),
    TT &&
    (“ (StringLookup s (@cons string head tail)) ”) &&
    (“ (StringNotIn s tail) ”) &&
    (“ (s <> head) ”) &&
    emp
    |--
    (
    TT &&
    (“ (StringNotIn s tail) ”) &&
    (“ (StringNotIn s (@cons string head tail)) ”) &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition string_literal_strategy4 :=
  forall (l : (@list string)) (LitMap : (string -> Z)) (s : string),
    TT &&
    emp **
    ((GlobalStrings_missing LitMap (@cons string s l))) **
    ((store_stringLit (LitMap s) s))
    |--
    (
    TT &&
    emp **
    ((GlobalStrings_missing LitMap l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition string_literal_strategy11 :=
  forall (xs : (@list string)) (s : string) (map : (string -> Z)),
    TT &&
    emp **
    ((GlobalStrings_missing map xs))
    |--
    (
    TT &&
    (“ (StringLookup s xs) ”) &&
    emp **
    ((GlobalStrings_missing map xs))
    ) ** (
    ALL (addr : Z),
      TT &&
      emp **
      ((store_stringLit addr s)) -*
      TT &&
      emp **
      ((store_stringLit addr s))
      ).

Definition string_literal_strategy15 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (s : string) (addr : Z),
    TT &&
    (“ (valid_stringLit s) ”) &&
    emp **
    ((CharArray.full addr ((StringLength s) + 1) (StringToList s ((StringLength s) + 1)))) -*
    TT &&
    emp **
    ((store_stringLit addr s))
    ).

Definition string_literal_strategy16 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (zs : (@list Z)) (addr : Z),
    TT &&
    (“ (valid_string zs) ”) &&
    emp **
    ((CharArray.full addr ((string_length zs) + 1) (c_string zs))) -*
    TT &&
    emp **
    ((store_string addr zs))
    ).

Module Type string_literal_Strategy_Correct.

  Axiom string_literal_strategy1_correctness : string_literal_strategy1.
  Axiom string_literal_strategy3_correctness : string_literal_strategy3.
  Axiom string_literal_strategy5_correctness : string_literal_strategy5.
  Axiom string_literal_strategy6_correctness : string_literal_strategy6.
  Axiom string_literal_strategy7_correctness : string_literal_strategy7.
  Axiom string_literal_strategy8_correctness : string_literal_strategy8.
  Axiom string_literal_strategy9_correctness : string_literal_strategy9.
  Axiom string_literal_strategy10_correctness : string_literal_strategy10.
  Axiom string_literal_strategy17_correctness : string_literal_strategy17.
  Axiom string_literal_strategy2_correctness : string_literal_strategy2.
  Axiom string_literal_strategy12_correctness : string_literal_strategy12.
  Axiom string_literal_strategy13_correctness : string_literal_strategy13.
  Axiom string_literal_strategy14_correctness : string_literal_strategy14.
  Axiom string_literal_strategy4_correctness : string_literal_strategy4.
  Axiom string_literal_strategy11_correctness : string_literal_strategy11.
  Axiom string_literal_strategy15_correctness : string_literal_strategy15.
  Axiom string_literal_strategy16_correctness : string_literal_strategy16.

End string_literal_Strategy_Correct.
