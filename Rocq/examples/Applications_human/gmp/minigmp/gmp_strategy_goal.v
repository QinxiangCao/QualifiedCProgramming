From Stdlib Require Import ZArith Bool List String Psatz.
From SimpleC.SL Require Import SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Module Export StrategyPredicates := gmp_c_program.RecordPredicates(naive_C_Rules).
Local Open Scope Z_scope.
Local Open Scope sac_scope.
Local Open Scope string.

Definition gmp_strategy20 :=
  forall (q : Z) (p : Z) (y : Z) (l1 : (@list Z)) (x : Z),
    TT &&
    (“ (p = q) ” || “ (q = p) ”) &&
    emp **
    ((UIntArray.seg p x y l1))
    |--
    (
    TT &&
    (“ (p = q) ” || “ (q = p) ”) &&
    emp
    ) ** (
    ALL (l2 : (@list Z)),
      TT &&
      (“ (l1 = l2) ”) &&
      emp -*
      TT &&
      emp **
      ((UIntArray.seg q x y l2))
      ).

Definition gmp_strategy1 :=
  forall (size : Z) (s : Z) (base : Z) (val : Z) (ptr : Z),
    TT &&
    (“ (size = s) ”) &&
    emp **
    ((mpd_store_Z_compact base ptr val size))
    |--
    (
    TT &&
    (“ (is_compact_Z base val size) ”) &&
    emp
    ) ** (
    ALL (v : Z),
      TT &&
      (“ (val = v) ”) &&
      emp -*
      TT &&
      emp **
      ((mpd_store_Z base ptr v s))
      ).

Definition gmp_strategy2 :=
  forall (n : Z) (x : Z),
    TT &&
    emp **
    ((store_Z x n))
    |--
    EX (ptr : Z) (size : Z) (cap : Z),
      (
      TT &&
      (“ ((Zabs size) <= cap) ”) &&
      (“ (same_sign n size) ”) &&
      emp **
      ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_size"))) size)) **
      ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_alloc"))) cap)) **
      ((poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_d"))) ptr)) **
      ((mpd_store_Z_compact (UINT_MOD) ptr (Zabs n) (Zabs size))) **
      ((UIntArray.undef_seg ptr (Zabs size) cap))
      ) ** (
      ALL (y : Z),
        TT &&
        emp **
        ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_size"))) y) || (poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_alloc"))) y) || (poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_d"))) y)) -*
        TT &&
        emp **
        ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_size"))) y) || (poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_alloc"))) y) || (poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_d"))) y))
        ).

Definition gmp_strategy3 :=
  forall (y : Z) (x : Z),
    TT &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_size"))) y) || (poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_alloc"))) y) || (poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_d"))) y))
    |--
    (
    TT &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_size"))) y) || (poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_alloc"))) y) || (poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_d"))) y))
    ) ** (
    ALL (size : Z) (n : Z) (cap : Z) (ptr : Z),
      TT &&
      (“ ((Zabs size) <= cap) ”) &&
      (“ (same_sign n size) ”) &&
      emp **
      ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_size"))) size)) **
      ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_alloc"))) cap)) **
      ((poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_d"))) ptr)) **
      ((mpd_store_Z_compact (UINT_MOD) ptr (Zabs n) (Zabs size))) **
      ((UIntArray.undef_seg ptr (Zabs size) cap)) -*
      TT &&
      emp **
      ((store_Z x n))
      ).

Definition gmp_strategy4 :=
  forall (size : Z) (n : Z) (x : Z),
    TT &&
    emp **
    ((store_Z_remain_size x n size))
    |--
    EX (ptr : Z) (old_size : Z) (cap : Z),
      (
      TT &&
      (“ ((Zabs size) <= cap) ”) &&
      (“ (same_sign n size) ”) &&
      emp **
      ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_size"))) old_size)) **
      ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_alloc"))) cap)) **
      ((poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_d"))) ptr)) **
      ((mpd_store_Z_compact (UINT_MOD) ptr (Zabs n) (Zabs size))) **
      ((UIntArray.undef_seg ptr (Zabs size) cap))
      ) ** (
      ALL (y : Z),
        TT &&
        emp **
        ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_size"))) y) || (poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_alloc"))) y) || (poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_d"))) y)) -*
        TT &&
        emp **
        ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_size"))) y) || (poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_alloc"))) y) || (poly_store FET_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "__mpz_struct")) "_mp_d"))) y))
        ).

Definition gmp_strategy21 :=
  forall (p : Z) (n : Z) (l : (@list Z)),
    TT &&
    emp **
    ((UIntArray.seg p 0 n l))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (v : Z),
      TT &&
      (“ (v = (list_to_Z (UINT_MOD) l)) ”) &&
      emp -*
      TT &&
      emp **
      ((mpd_store_Z (UINT_MOD) p v n))
      ).

Module Type gmp_Strategy_Correct.

  Axiom gmp_strategy20_correctness : gmp_strategy20.
  Axiom gmp_strategy1_correctness : gmp_strategy1.
  Axiom gmp_strategy2_correctness : gmp_strategy2.
  Axiom gmp_strategy3_correctness : gmp_strategy3.
  Axiom gmp_strategy4_correctness : gmp_strategy4.
  Axiom gmp_strategy21_correctness : gmp_strategy21.

End gmp_Strategy_Correct.
