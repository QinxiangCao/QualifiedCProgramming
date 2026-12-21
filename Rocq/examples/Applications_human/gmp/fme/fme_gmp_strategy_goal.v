From Stdlib Require Import ZArith Bool List String Psatz.
From SimpleC.SL Require Import SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
From SimpleC.EE.Applications_human.gmp.fme Require Import fme_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.fme.fme_gmp_lib.
Local Open Scope monad.
Module Export StrategyPredicates := fme_gmp_c_program.RecordPredicates(naive_C_Rules).
Local Open Scope Z_scope.
Local Open Scope sac_scope.
Local Open Scope string.

Definition fme_gmp_strategy5 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (l : (@list Constraint)) (n : Z),
    TT &&
    (“ (l = (@nil Constraint)) ”) &&
    emp -*
    TT &&
    emp **
    ((InequList 0 n l))
    ).

Definition fme_gmp_strategy6 :=
  forall (p : Z) (l0 : (@list Constraint)) (x0 : Constraint) (n1 : Z),
    TT &&
    emp **
    ((InequList p n1 (@cons Constraint x0 l0)))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l1 : (@list Constraint)) (n2 : Z) (x1 : Constraint),
      TT &&
      (“ (n1 = n2) ”) &&
      (“ (x0 = x1) ”) &&
      (“ (l0 = l1) ”) &&
      emp -*
      TT &&
      emp **
      ((InequList p n2 (@cons Constraint x1 l1)))
      ).

Definition fme_gmp_strategy18 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (l : (@list Constraint)) (p : Z) (l0 : (@list Constraint)) (n : Z),
    TT &&
    (“ (l = (@nil Constraint)) ”) &&
    emp **
    ((InequList p n l0)) -*
    TT &&
    emp **
    ((InequList_seg p p n l)) **
    ((InequList p n l0))
    ).

Definition fme_gmp_strategy19 :=
  forall (p : Z) (n1 : Z) (l1 : (@list Constraint)) (q : Z),
    TT &&
    emp **
    ((InequList_seg p q n1 l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l2 : (@list Constraint)) (n2 : Z),
      TT &&
      (“ (n1 = n2) ”) &&
      (“ (l1 = l2) ”) &&
      emp -*
      TT &&
      emp **
      ((InequList_seg p q n2 l2))
      ).

Definition fme_gmp_strategy7 :=
  forall (p : Z) (l0 : (@list Constraint)) (n1 : Z),
    TT &&
    emp **
    ((InequList p n1 l0))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l1 : (@list Constraint)) (n2 : Z),
      TT &&
      (“ (n1 = n2) ”) &&
      (“ (l0 = l1) ”) &&
      emp -*
      TT &&
      emp **
      ((InequList p n2 l1))
      ).

Definition fme_gmp_strategy13 :=
  forall (p : Z) (l1 : Constraint) (n1 : Z),
    TT &&
    emp **
    ((mpz_coef_array p n1 l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l2 : Constraint) (n2 : Z),
      TT &&
      (“ (n1 = n2) ”) &&
      (“ (l1 = l2) ”) &&
      emp -*
      TT &&
      emp **
      ((mpz_coef_array p n2 l2))
      ).

Definition fme_gmp_strategy15 :=
  forall (p : Z) (n : Z) (i : Z) (l : Constraint),
    TT &&
    (“ (0 <= i) ”) &&
    (“ (i < n) ”) &&
    (“ (p <> 0) ”) &&
    emp **
    ((mpz_coef_array p n l))
    |--
    (
    TT &&
    emp **
    ((mpz_coef_array_missing_i_rec p i 0 n l))
    ) ** (
    ALL (v : Z),
      TT &&
      (“ (v = (coef_Znth i l 0)) ”) &&
      emp -*
      TT &&
      emp **
      ((store_Z (p + (i * (sizeof_front_end_type (FET_struct ("__mpz_struct"))))) v))
      ).

Definition fme_gmp_strategy115 :=
  forall (p : Z) (n : Z) (l : Constraint),
    TT &&
    (“ (0 < n) ”) &&
    (“ (p <> 0) ”) &&
    emp **
    ((mpz_coef_array p n l))
    |--
    (
    TT &&
    emp **
    ((mpz_coef_array_missing_i_rec p 0 0 n l))
    ) ** (
    ALL (v : Z),
      TT &&
      (“ (v = (coef_Znth 0 l 0)) ”) &&
      emp -*
      TT &&
      emp **
      ((store_Z p v))
      ).

Definition fme_gmp_strategy16 :=
  forall (p : Z) (n : Z) (i : Z) (l : Constraint),
    TT &&
    (“ (0 <= i) ”) &&
    (“ (i < n) ”) &&
    (“ (p <> 0) ”) &&
    emp **
    ((mpz_coef_array_missing_i_rec p i 0 n l)) **
    ((store_Z (p + (i * (sizeof_front_end_type (FET_struct ("__mpz_struct"))))) (coef_Znth i l 0)))
    |--
    (
    TT &&
    emp **
    ((mpz_coef_array p n l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition fme_gmp_strategy116 :=
  forall (p : Z) (n : Z) (l : Constraint),
    TT &&
    (“ (0 < n) ”) &&
    (“ (p <> 0) ”) &&
    emp **
    ((mpz_coef_array_missing_i_rec p 0 0 n l)) **
    ((store_Z p (coef_Znth 0 l 0)))
    |--
    (
    TT &&
    emp **
    ((mpz_coef_array p n l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition fme_gmp_strategy8 :=
  forall (m : Z) (n : Z) (p : Z) (l0 : (@list Constraint)),
    TT &&
    (“ (n = m) ” || “ (m = n) ”) &&
    emp **
    ((InequList p n l0))
    |--
    (
    TT &&
    (“ (n = m) ” || “ (m = n) ”) &&
    emp
    ) ** (
    ALL (l1 : (@list Constraint)),
      TT &&
      (“ (l0 = l1) ”) &&
      emp -*
      TT &&
      emp **
      ((InequList p m l1))
      ).

Definition fme_gmp_strategy14 :=
  forall (m : Z) (n : Z) (p : Z) (l1 : Constraint),
    TT &&
    (“ (n = m) ” || “ (m = n) ”) &&
    emp **
    ((mpz_coef_array p n l1))
    |--
    (
    TT &&
    (“ (n = m) ” || “ (m = n) ”) &&
    emp
    ) ** (
    ALL (l2 : Constraint),
      TT &&
      (“ (l1 = l2) ”) &&
      emp -*
      TT &&
      emp **
      ((mpz_coef_array p m l2))
      ).

Definition fme_gmp_strategy11 :=
  forall (p : Z) (l : (@list Constraint)) (x : Constraint) (n : Z),
    TT &&
    emp **
    ((InequList p n (@cons Constraint x l)))
    |--
    EX (y : Z) (h : Z),
      (
      TT &&
      (“ (h <> 0) ”) &&
      emp **
      ((poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_alias "InequList")) "coef"))) h)) **
      ((mpz_coef_array h n x)) **
      ((poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_alias "InequList")) "next"))) y)) **
      ((InequList y n l))
      ) ** (
      TT &&
      emp -*
      TT &&
      emp
      ).

Definition fme_gmp_strategy12 :=
  forall (p : Z),
    TT &&
    (“ (p <> 0) ” || “ (0 <> p) ”) &&
    emp
    |--
    (
    TT &&
    (“ (p <> 0) ” || “ (0 <> p) ”) &&
    emp
    ) ** (
    ALL (h : Z) (x : Constraint) (y : Z) (l : (@list Constraint)) (n : Z),
      TT &&
      (“ (h <> 0) ”) &&
      emp **
      ((poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_alias "InequList")) "coef"))) h)) **
      ((mpz_coef_array h n x)) **
      ((poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_alias "InequList")) "next"))) y)) **
      ((InequList y n l)) -*
      TT &&
      emp **
      ((InequList p n (@cons Constraint x l)))
      ).

Definition fme_gmp_strategy17 :=
  forall (p : Z) (n : Z) (i : Z) (l : Constraint) (v : Z),
    TT &&
    (“ (1 <= i) ”) &&
    (“ (i < n) ”) &&
    (“ (p <> 0) ”) &&
    emp **
    ((mpz_coef_array_missing_i_rec p i 0 n l)) **
    ((store_Z (p + (i * (sizeof_front_end_type (FET_struct ("__mpz_struct"))))) v))
    |--
    (
    TT &&
    emp **
    ((mpz_coef_array p n (coef_replace_Znth i v l)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition fme_gmp_strategy9 :=
  forall (p : Z) (l : (@list Constraint)) (n : Z),
    TT &&
    (“ (p <> 0) ” || “ (0 <> p) ”) &&
    emp **
    ((InequList p n l))
    |--
    EX (x : Constraint) (l0 : (@list Constraint)),
      (
      TT &&
      (“ (p <> 0) ” || “ (0 <> p) ”) &&
      (“ (l = (@cons Constraint x l0)) ”) &&
      emp **
      ((InequList p n (@cons Constraint x l0)))
      ) ** (
      ALL (q : Z),
        TT &&
        emp **
        ((poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_alias "InequList")) "coef"))) q) || (poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_alias "InequList")) "next"))) q)) -*
        TT &&
        emp **
        ((poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_alias "InequList")) "coef"))) q) || (poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_alias "InequList")) "next"))) q))
        ).

Definition fme_gmp_strategy10 :=
  forall (p : Z),
    TT &&
    (“ (p <> 0) ” || “ (0 <> p) ”) &&
    emp
    |--
    (
    TT &&
    (“ (p <> 0) ” || “ (0 <> p) ”) &&
    emp
    ) ** (
    ALL (l : (@list Constraint)) (x : Constraint) (l0 : (@list Constraint)) (n : Z),
      TT &&
      (“ (l = (@cons Constraint x l0)) ”) &&
      emp **
      ((InequList p n (@cons Constraint x l0))) -*
      TT &&
      emp **
      ((InequList p n l))
      ).

Module Type fme_gmp_Strategy_Correct.

  Axiom fme_gmp_strategy5_correctness : fme_gmp_strategy5.
  Axiom fme_gmp_strategy6_correctness : fme_gmp_strategy6.
  Axiom fme_gmp_strategy18_correctness : fme_gmp_strategy18.
  Axiom fme_gmp_strategy19_correctness : fme_gmp_strategy19.
  Axiom fme_gmp_strategy7_correctness : fme_gmp_strategy7.
  Axiom fme_gmp_strategy13_correctness : fme_gmp_strategy13.
  Axiom fme_gmp_strategy15_correctness : fme_gmp_strategy15.
  Axiom fme_gmp_strategy115_correctness : fme_gmp_strategy115.
  Axiom fme_gmp_strategy16_correctness : fme_gmp_strategy16.
  Axiom fme_gmp_strategy116_correctness : fme_gmp_strategy116.
  Axiom fme_gmp_strategy8_correctness : fme_gmp_strategy8.
  Axiom fme_gmp_strategy14_correctness : fme_gmp_strategy14.
  Axiom fme_gmp_strategy11_correctness : fme_gmp_strategy11.
  Axiom fme_gmp_strategy12_correctness : fme_gmp_strategy12.
  Axiom fme_gmp_strategy17_correctness : fme_gmp_strategy17.
  Axiom fme_gmp_strategy9_correctness : fme_gmp_strategy9.
  Axiom fme_gmp_strategy10_correctness : fme_gmp_strategy10.

End fme_gmp_Strategy_Correct.
