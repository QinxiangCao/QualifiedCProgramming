From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P057_1355C_count_triangles_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64; i64], i64)%ctype
  (fun '((_ as A), ((_ as B), ((_ as C), (_ as D)))) =>
  (“ (1 <= A) ”
  &&  “ (A <= B) ”
  &&  “ (B <= C) ”
  &&  “ (C <= D) ”
  &&  “ (D <= 500000) ”
  &&  emp))
  (fun '((_ as A), ((_ as B), ((_ as C), (_ as D)))) retval =>
  (“ (Spec A B C D retval ) ”
  &&  emp))
  F.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)),
  ((( &( "total" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)),
  ((( &( "s" ) )) # Int64  |->_)
  **  ((( &( "total" ) )) # Int64  |-> 0)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
|--
  “ ((A + B ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (A + B )) ”
.

Definition solver_safety_wit_3 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)) (PreH6 : ((A + B ) <= s)) (PreH7 : (s <= ((B + C ) + 1 ))) (PreH8 : (0 <= total)) (PreH9 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH10 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((B + C ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (B + C )) ”
.

Definition solver_safety_wit_4 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (s <= (B + C ))) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= ((B + C ) + 1 ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (TrianglePrefix A B C D s total )),
  ((( &( "xlo" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((s - C ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s - C )) ”
.

Definition solver_safety_wit_5 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (A <= (s - C ))) (PreH2 : (s <= (B + C ))) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= ((B + C ) + 1 ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (TrianglePrefix A B C D s total )),
  ((( &( "xlo" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((s - C ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s - C )) ”
.

Definition solver_safety_wit_6 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (A > (s - C ))) (PreH2 : (s <= (B + C ))) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= ((B + C ) + 1 ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (TrianglePrefix A B C D s total )),
  ((( &( "xhi" ) )) # Int64  |->_)
  **  ((( &( "xlo" ) )) # Int64  |-> A)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((s - B ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s - B )) ”
.

Definition solver_safety_wit_7 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B >= (s - B ))) (PreH2 : (A > (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  ((( &( "xhi" ) )) # Int64  |->_)
  **  ((( &( "xlo" ) )) # Int64  |-> A)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((s - B ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s - B )) ”
.

Definition solver_safety_wit_8 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (A <= (s - C ))) (PreH2 : (s <= (B + C ))) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= ((B + C ) + 1 ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (TrianglePrefix A B C D s total )),
  ((( &( "xhi" ) )) # Int64  |->_)
  **  ((( &( "xlo" ) )) # Int64  |-> (s - C ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((s - B ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s - B )) ”
.

Definition solver_safety_wit_9 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B >= (s - B ))) (PreH2 : (A <= (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  ((( &( "xhi" ) )) # Int64  |->_)
  **  ((( &( "xlo" ) )) # Int64  |-> (s - C ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((s - B ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s - B )) ”
.

Definition solver_safety_wit_10 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo > xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ False ”
.

Definition solver_safety_wit_11 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "pairs" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ (((xhi - xlo ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((xhi - xlo ) + 1 )) ”
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "pairs" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ (((xhi - xlo ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((xhi - xlo ) + 1 )) ”
).

Definition solver_safety_wit_11_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "pairs" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ (((xhi - xlo ) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_11_split_goal_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "pairs" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ ((INT64_MIN) <= ((xhi - xlo ) + 1 )) ”
.

Definition solver_safety_wit_12 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "pairs" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ ((xhi - xlo ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (xhi - xlo )) ”
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "pairs" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ ((xhi - xlo ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (xhi - xlo )) ”
).

Definition solver_safety_wit_12_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "pairs" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ ((xhi - xlo ) <= INT64_MAX) ”
.

Definition solver_safety_wit_12_split_goal_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "pairs" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ ((INT64_MIN) <= (xhi - xlo )) ”
.

Definition solver_safety_wit_13 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "pairs" ) )) # Int64  |->_)
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "zhi" ) )) # Int64  |->_)
  **  ((( &( "pairs" ) )) # Int64  |-> ((xhi - xlo ) + 1 ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ ((s - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s - 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (xlo <= xhi)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (TrianglePrefix A B C D s total )),
  ((( &( "zhi" ) )) # Int64  |->_)
  **  ((( &( "pairs" ) )) # Int64  |-> ((xhi - xlo ) + 1 ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (D >= (s - 1 ))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= (B + C ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (xlo = (Z.max (A) ((s - C ))))) (PreH13 : (xhi = (Z.min (B) ((s - B ))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total )),
  ((( &( "zhi" ) )) # Int64  |->_)
  **  ((( &( "pairs" ) )) # Int64  |-> ((xhi - xlo ) + 1 ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ ((s - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s - 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (D >= (s - 1 ))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= (B + C ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (xlo = (Z.max (A) ((s - C ))))) (PreH13 : (xhi = (Z.min (B) ((s - B ))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total )),
  ((( &( "zhi" ) )) # Int64  |->_)
  **  ((( &( "pairs" ) )) # Int64  |-> ((xhi - xlo ) + 1 ))
  **  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
  **  ((( &( "pairs" ) )) # Int64  |-> pairs)
  **  ((( &( "zhi" ) )) # Int64  |-> zhi)
|--
  “ ((total + (pairs * ((zhi - C ) + 1 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + (pairs * ((zhi - C ) + 1 ) ) )) ”
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
  **  ((( &( "pairs" ) )) # Int64  |-> pairs)
  **  ((( &( "zhi" ) )) # Int64  |-> zhi)
|--
  “ ((total + (pairs * ((zhi - C ) + 1 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + (pairs * ((zhi - C ) + 1 ) ) )) ”
).

Definition solver_safety_wit_18_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
  **  ((( &( "pairs" ) )) # Int64  |-> pairs)
  **  ((( &( "zhi" ) )) # Int64  |-> zhi)
|--
  “ ((total + (pairs * ((zhi - C ) + 1 ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_18_split_goal_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
  **  ((( &( "pairs" ) )) # Int64  |-> pairs)
  **  ((( &( "zhi" ) )) # Int64  |-> zhi)
|--
  “ ((INT64_MIN) <= (total + (pairs * ((zhi - C ) + 1 ) ) )) ”
.

Definition solver_safety_wit_19 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
  **  ((( &( "pairs" ) )) # Int64  |-> pairs)
  **  ((( &( "zhi" ) )) # Int64  |-> zhi)
|--
  “ ((pairs * ((zhi - C ) + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (pairs * ((zhi - C ) + 1 ) )) ”
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
  **  ((( &( "pairs" ) )) # Int64  |-> pairs)
  **  ((( &( "zhi" ) )) # Int64  |-> zhi)
|--
  “ ((pairs * ((zhi - C ) + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (pairs * ((zhi - C ) + 1 ) )) ”
).

Definition solver_safety_wit_19_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
  **  ((( &( "pairs" ) )) # Int64  |-> pairs)
  **  ((( &( "zhi" ) )) # Int64  |-> zhi)
|--
  “ ((pairs * ((zhi - C ) + 1 ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_19_split_goal_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
  **  ((( &( "pairs" ) )) # Int64  |-> pairs)
  **  ((( &( "zhi" ) )) # Int64  |-> zhi)
|--
  “ ((INT64_MIN) <= (pairs * ((zhi - C ) + 1 ) )) ”
.

Definition solver_safety_wit_20 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
  **  ((( &( "pairs" ) )) # Int64  |-> pairs)
  **  ((( &( "zhi" ) )) # Int64  |-> zhi)
|--
  “ (((zhi - C ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((zhi - C ) + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
  **  ((( &( "pairs" ) )) # Int64  |-> pairs)
  **  ((( &( "zhi" ) )) # Int64  |-> zhi)
|--
  “ ((zhi - C ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (zhi - C )) ”
.

Definition solver_safety_wit_22 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  ((( &( "xlo" ) )) # Int64  |-> xlo)
  **  ((( &( "xhi" ) )) # Int64  |-> xhi)
  **  ((( &( "pairs" ) )) # Int64  |-> pairs)
  **  ((( &( "zhi" ) )) # Int64  |-> zhi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_23 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> (total + (pairs * ((zhi - C ) + 1 ) ) ))
|--
  “ ((s + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s + 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> (total + (pairs * ((zhi - C ) + 1 ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi < C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((s + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s + 1 )) ”
.

Definition solver_safety_wit_26 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi < C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((( &( "A" ) )) # Int64  |-> A)
  **  ((( &( "B" ) )) # Int64  |-> B)
  **  ((( &( "C" ) )) # Int64  |-> C)
  **  ((( &( "D" ) )) # Int64  |-> D)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= B) ”
  &&  “ (B <= C) ”
  &&  “ (C <= D) ”
  &&  “ (D <= 500000) ”
  &&  “ ((A + B ) <= (A + B )) ”
  &&  “ ((A + B ) <= ((B + C ) + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (((A + B ) - (A + B ) ) * 250000000000 )) ”
  &&  “ (TrianglePrefix A B C D (A + B ) 0 ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)),
  TT && emp 
|--
  “ (TrianglePrefix A B C D (A + B ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z)  (PreH1 : (1 <= A)) (PreH2 : (A <= B)) (PreH3 : (B <= C)) (PreH4 : (C <= D)) (PreH5 : (D <= 500000)),
  (TrianglePrefix A B C D (A + B ) 0 )
.

Definition solver_entail_wit_2_1 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B < (s - B ))) (PreH2 : (A > (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= B) ”
  &&  “ (B <= C) ”
  &&  “ (C <= D) ”
  &&  “ (D <= 500000) ”
  &&  “ ((A + B ) <= s) ”
  &&  “ (s <= (B + C )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= ((s - (A + B ) ) * 250000000000 )) ”
  &&  “ (A = (Z.max (A) ((s - C )))) ”
  &&  “ (B = (Z.min (B) ((s - B )))) ”
  &&  “ (A <= B) ”
  &&  “ (TrianglePrefix A B C D s total ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B < (s - B ))) (PreH2 : (A > (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (B = (Z.min (B) ((s - B )))) ”
  &&  “ (A = (Z.max (A) ((s - C )))) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B < (s - B ))) (PreH2 : (A > (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  (B = (Z.min (B) ((s - B ))))
.

Definition solver_entail_wit_2_1_split_goal_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B < (s - B ))) (PreH2 : (A > (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  (A = (Z.max (A) ((s - C ))))
.

Definition solver_entail_wit_2_2 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B >= (s - B ))) (PreH2 : (A > (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= B) ”
  &&  “ (B <= C) ”
  &&  “ (C <= D) ”
  &&  “ (D <= 500000) ”
  &&  “ ((A + B ) <= s) ”
  &&  “ (s <= (B + C )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= ((s - (A + B ) ) * 250000000000 )) ”
  &&  “ (A = (Z.max (A) ((s - C )))) ”
  &&  “ ((s - B ) = (Z.min (B) ((s - B )))) ”
  &&  “ (A <= (s - B )) ”
  &&  “ (TrianglePrefix A B C D s total ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B >= (s - B ))) (PreH2 : (A > (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ ((s - B ) = (Z.min (B) ((s - B )))) ”
  &&  “ (A = (Z.max (A) ((s - C )))) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B >= (s - B ))) (PreH2 : (A > (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  ((s - B ) = (Z.min (B) ((s - B ))))
.

Definition solver_entail_wit_2_2_split_goal_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B >= (s - B ))) (PreH2 : (A > (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  (A = (Z.max (A) ((s - C ))))
.

Definition solver_entail_wit_2_3 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B < (s - B ))) (PreH2 : (A <= (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= B) ”
  &&  “ (B <= C) ”
  &&  “ (C <= D) ”
  &&  “ (D <= 500000) ”
  &&  “ ((A + B ) <= s) ”
  &&  “ (s <= (B + C )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= ((s - (A + B ) ) * 250000000000 )) ”
  &&  “ ((s - C ) = (Z.max (A) ((s - C )))) ”
  &&  “ (B = (Z.min (B) ((s - B )))) ”
  &&  “ ((s - C ) <= B) ”
  &&  “ (TrianglePrefix A B C D s total ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B < (s - B ))) (PreH2 : (A <= (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (B = (Z.min (B) ((s - B )))) ”
  &&  “ ((s - C ) = (Z.max (A) ((s - C )))) ”
  &&  emp
).

Definition solver_entail_wit_2_3_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B < (s - B ))) (PreH2 : (A <= (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  (B = (Z.min (B) ((s - B ))))
.

Definition solver_entail_wit_2_3_split_goal_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B < (s - B ))) (PreH2 : (A <= (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  ((s - C ) = (Z.max (A) ((s - C ))))
.

Definition solver_entail_wit_2_4 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B >= (s - B ))) (PreH2 : (A <= (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= B) ”
  &&  “ (B <= C) ”
  &&  “ (C <= D) ”
  &&  “ (D <= 500000) ”
  &&  “ ((A + B ) <= s) ”
  &&  “ (s <= (B + C )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= ((s - (A + B ) ) * 250000000000 )) ”
  &&  “ ((s - C ) = (Z.max (A) ((s - C )))) ”
  &&  “ ((s - B ) = (Z.min (B) ((s - B )))) ”
  &&  “ ((s - C ) <= (s - B )) ”
  &&  “ (TrianglePrefix A B C D s total ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B >= (s - B ))) (PreH2 : (A <= (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ ((s - B ) = (Z.min (B) ((s - B )))) ”
  &&  “ ((s - C ) = (Z.max (A) ((s - C )))) ”
  &&  emp
).

Definition solver_entail_wit_2_4_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B >= (s - B ))) (PreH2 : (A <= (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  ((s - B ) = (Z.min (B) ((s - B ))))
.

Definition solver_entail_wit_2_4_split_goal_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (B >= (s - B ))) (PreH2 : (A <= (s - C ))) (PreH3 : (s <= (B + C ))) (PreH4 : (1 <= A)) (PreH5 : (A <= B)) (PreH6 : (B <= C)) (PreH7 : (C <= D)) (PreH8 : (D <= 500000)) (PreH9 : ((A + B ) <= s)) (PreH10 : (s <= ((B + C ) + 1 ))) (PreH11 : (0 <= total)) (PreH12 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH13 : (TrianglePrefix A B C D s total )),
  ((s - C ) = (Z.max (A) ((s - C ))))
.

Definition solver_entail_wit_3_1 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (D < (s - 1 ))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= (B + C ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (xlo = (Z.max (A) ((s - C ))))) (PreH13 : (xhi = (Z.min (B) ((s - B ))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= B) ”
  &&  “ (B <= C) ”
  &&  “ (C <= D) ”
  &&  “ (D <= 500000) ”
  &&  “ ((A + B ) <= s) ”
  &&  “ (s <= (B + C )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= ((s - (A + B ) ) * 250000000000 )) ”
  &&  “ (xlo = (Z.max (A) ((s - C )))) ”
  &&  “ (xhi = (Z.min (B) ((s - B )))) ”
  &&  “ (xlo <= xhi) ”
  &&  “ (((xhi - xlo ) + 1 ) = ((xhi - xlo ) + 1 )) ”
  &&  “ (1 <= ((xhi - xlo ) + 1 )) ”
  &&  “ (((xhi - xlo ) + 1 ) <= 500000) ”
  &&  “ (D = (Z.min (D) ((s - 1 )))) ”
  &&  “ (TrianglePrefix A B C D s total ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (D < (s - 1 ))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= (B + C ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (xlo = (Z.max (A) ((s - C ))))) (PreH13 : (xhi = (Z.min (B) ((s - B ))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (D = (Z.min (D) ((s - 1 )))) ”
  &&  “ (((xhi - xlo ) + 1 ) <= 500000) ”
  &&  emp
).

Definition solver_entail_wit_3_1_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (D < (s - 1 ))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= (B + C ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (xlo = (Z.max (A) ((s - C ))))) (PreH13 : (xhi = (Z.min (B) ((s - B ))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total )),
  (D = (Z.min (D) ((s - 1 ))))
.

Definition solver_entail_wit_3_1_split_goal_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (D < (s - 1 ))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= (B + C ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (xlo = (Z.max (A) ((s - C ))))) (PreH13 : (xhi = (Z.min (B) ((s - B ))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total )),
  (((xhi - xlo ) + 1 ) <= 500000)
.

Definition solver_entail_wit_3_2 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (D >= (s - 1 ))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= (B + C ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (xlo = (Z.max (A) ((s - C ))))) (PreH13 : (xhi = (Z.min (B) ((s - B ))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= B) ”
  &&  “ (B <= C) ”
  &&  “ (C <= D) ”
  &&  “ (D <= 500000) ”
  &&  “ ((A + B ) <= s) ”
  &&  “ (s <= (B + C )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= ((s - (A + B ) ) * 250000000000 )) ”
  &&  “ (xlo = (Z.max (A) ((s - C )))) ”
  &&  “ (xhi = (Z.min (B) ((s - B )))) ”
  &&  “ (xlo <= xhi) ”
  &&  “ (((xhi - xlo ) + 1 ) = ((xhi - xlo ) + 1 )) ”
  &&  “ (1 <= ((xhi - xlo ) + 1 )) ”
  &&  “ (((xhi - xlo ) + 1 ) <= 500000) ”
  &&  “ ((s - 1 ) = (Z.min (D) ((s - 1 )))) ”
  &&  “ (TrianglePrefix A B C D s total ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (D >= (s - 1 ))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= (B + C ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (xlo = (Z.max (A) ((s - C ))))) (PreH13 : (xhi = (Z.min (B) ((s - B ))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ ((s - 1 ) = (Z.min (D) ((s - 1 )))) ”
  &&  “ (((xhi - xlo ) + 1 ) <= 500000) ”
  &&  emp
).

Definition solver_entail_wit_3_2_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (D >= (s - 1 ))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= (B + C ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (xlo = (Z.max (A) ((s - C ))))) (PreH13 : (xhi = (Z.min (B) ((s - B ))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total )),
  ((s - 1 ) = (Z.min (D) ((s - 1 ))))
.

Definition solver_entail_wit_3_2_split_goal_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z)  (PreH1 : (D >= (s - 1 ))) (PreH2 : (xlo <= xhi)) (PreH3 : (1 <= A)) (PreH4 : (A <= B)) (PreH5 : (B <= C)) (PreH6 : (C <= D)) (PreH7 : (D <= 500000)) (PreH8 : ((A + B ) <= s)) (PreH9 : (s <= (B + C ))) (PreH10 : (0 <= total)) (PreH11 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH12 : (xlo = (Z.max (A) ((s - C ))))) (PreH13 : (xhi = (Z.min (B) ((s - B ))))) (PreH14 : (xlo <= xhi)) (PreH15 : (TrianglePrefix A B C D s total )),
  (((xhi - xlo ) + 1 ) <= 500000)
.

Definition solver_entail_wit_4_1 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= B) ”
  &&  “ (B <= C) ”
  &&  “ (C <= D) ”
  &&  “ (D <= 500000) ”
  &&  “ ((A + B ) <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= ((B + C ) + 1 )) ”
  &&  “ (0 <= (total + (pairs * ((zhi - C ) + 1 ) ) )) ”
  &&  “ ((total + (pairs * ((zhi - C ) + 1 ) ) ) <= (((s + 1 ) - (A + B ) ) * 250000000000 )) ”
  &&  “ (TrianglePrefix A B C D (s + 1 ) (total + (pairs * ((zhi - C ) + 1 ) ) ) ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (TrianglePrefix A B C D (s + 1 ) (total + (((xhi - xlo ) + 1 ) * ((zhi - C ) + 1 ) ) ) ) ”
  &&  “ ((total + (((xhi - xlo ) + 1 ) * ((zhi - C ) + 1 ) ) ) <= (((s + 1 ) - (A + B ) ) * 250000000000 )) ”
  &&  “ (0 <= (total + (((xhi - xlo ) + 1 ) * ((zhi - C ) + 1 ) ) )) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  (TrianglePrefix A B C D (s + 1 ) (total + (((xhi - xlo ) + 1 ) * ((zhi - C ) + 1 ) ) ) )
.

Definition solver_entail_wit_4_1_split_goal_2 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  ((total + (((xhi - xlo ) + 1 ) * ((zhi - C ) + 1 ) ) ) <= (((s + 1 ) - (A + B ) ) * 250000000000 ))
.

Definition solver_entail_wit_4_1_split_goal_3 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi >= C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  (0 <= (total + (((xhi - xlo ) + 1 ) * ((zhi - C ) + 1 ) ) ))
.

Definition solver_entail_wit_4_2 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi < C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (1 <= A) ”
  &&  “ (A <= B) ”
  &&  “ (B <= C) ”
  &&  “ (C <= D) ”
  &&  “ (D <= 500000) ”
  &&  “ ((A + B ) <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= ((B + C ) + 1 )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (((s + 1 ) - (A + B ) ) * 250000000000 )) ”
  &&  “ (TrianglePrefix A B C D (s + 1 ) total ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi < C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (TrianglePrefix A B C D (s + 1 ) total ) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z) (xlo: Z) (xhi: Z) (pairs: Z) (zhi: Z)  (PreH1 : (zhi < C)) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= (B + C ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (xlo = (Z.max (A) ((s - C ))))) (PreH12 : (xhi = (Z.min (B) ((s - B ))))) (PreH13 : (xlo <= xhi)) (PreH14 : (pairs = ((xhi - xlo ) + 1 ))) (PreH15 : (1 <= pairs)) (PreH16 : (pairs <= 500000)) (PreH17 : (zhi = (Z.min (D) ((s - 1 ))))) (PreH18 : (TrianglePrefix A B C D s total )),
  (TrianglePrefix A B C D (s + 1 ) total )
.

Definition solver_return_wit_1 :=
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (s > (B + C ))) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= ((B + C ) + 1 ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (Spec A B C D total ) ”
  &&  emp
) \/
(
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (s > (B + C ))) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= ((B + C ) + 1 ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (TrianglePrefix A B C D s total )),
  TT && emp 
|--
  “ (Spec A B C D total ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (A: Z) (B: Z) (C: Z) (D: Z) (s: Z) (total: Z)  (PreH1 : (s > (B + C ))) (PreH2 : (1 <= A)) (PreH3 : (A <= B)) (PreH4 : (B <= C)) (PreH5 : (C <= D)) (PreH6 : (D <= 500000)) (PreH7 : ((A + B ) <= s)) (PreH8 : (s <= ((B + C ) + 1 ))) (PreH9 : (0 <= total)) (PreH10 : (total <= ((s - (A + B ) ) * 250000000000 ))) (PreH11 : (TrianglePrefix A B C D s total )),
  (Spec A B C D total )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Axiom proof_of_solver_entail_wit_2_4 : solver_entail_wit_2_4.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.

End VC_Correct.
