From Stdlib Require Import ZArith Bool List String Psatz.
From SimpleC.SL Require Import SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac_scope.
Local Open Scope string.

Definition int_ptr_array2_strategy1 :=
  forall (i : Z) (n : Z) (p : Z) (rows : (@list (@list Z))) `((@Inhabited (@list Z))),
    TT &&
    (“ (0 <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((IntPtrArray2.full p n rows))
    |--
    EX (row_ptr : Z),
      (
      TT &&
      emp **
      ((IntPtrArray2.missing_i p n i row_ptr rows)) **
      ((IntArray.full row_ptr (@Zlength Z (Znth i rows inhabitant)) (Znth i rows inhabitant)))
      ) ** (
      ALL (v : Z),
        TT &&
        (“ (v = row_ptr) ”) &&
        emp -*
        TT &&
        emp **
        ((poly_store FET_ptr (p + (i * sizeof(PTR))) v))
        ).

Definition int_ptr_array2_strategy4 :=
  forall (p : Z) (rows1 : (@list (@list Z))) (n : Z),
    TT &&
    emp **
    ((IntPtrArray2.full p n rows1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (rows2 : (@list (@list Z))),
      TT &&
      (“ (rows1 = rows2) ”) &&
      emp -*
      TT &&
      emp **
      ((IntPtrArray2.full p n rows2))
      ).

Module Type int_ptr_array2_Strategy_Correct.

  Axiom int_ptr_array2_strategy1_correctness : int_ptr_array2_strategy1.
  Axiom int_ptr_array2_strategy4_correctness : int_ptr_array2_strategy4.

End int_ptr_array2_Strategy_Correct.
