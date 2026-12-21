From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1040 Require Import P1040_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1040 Require Import P1040_c_program_spec.
Import P1040_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1040.P1040_lib.
Local Open Scope sac_scope.

(*----- Function p1040_preorder -----*)

Definition p1040_preorder_safety_wit_1 :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= pivot)) (PreH9 : (pivot <= right)) (PreH10 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH11 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
|--
  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition p1040_preorder_safety_wit_2 :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= pivot)) (PreH9 : (pivot <= right)) (PreH10 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH11 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
|--
  “ ((pivot - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot - 1 )) ”
.

Definition p1040_preorder_safety_wit_3 :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= pivot)) (PreH9 : (pivot <= right)) (PreH10 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH11 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1040_preorder_safety_wit_4 :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= pivot)) (PreH9 : (pivot <= right)) (PreH10 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH11 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1040_preorder_safety_wit_5 :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z) (retval: Z) (out_2: (@list Z))  (PreH1 : (retval = ((((pos + 1 ) + (pivot - 1 ) ) - left ) + 1 ))) (PreH2 : (WrittenPreorder rs out out_2 left (pivot - 1 ) (pos + 1 ) )) (PreH3 : (1 <= left)) (PreH4 : (left <= (right + 1 ))) (PreH5 : (0 <= right)) (PreH6 : (right < 30)) (PreH7 : (1 <= pos)) (PreH8 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH9 : (RootsInRange rs left right )) (PreH10 : (left <= pivot)) (PreH11 : (pivot <= right)) (PreH12 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH13 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out_2 )
  **  ((( &( "next" ) )) # Int  |-> retval)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition p1040_preorder_safety_wit_6 :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z) (retval: Z) (out_2: (@list Z))  (PreH1 : (retval = ((((pos + 1 ) + (pivot - 1 ) ) - left ) + 1 ))) (PreH2 : (WrittenPreorder rs out out_2 left (pivot - 1 ) (pos + 1 ) )) (PreH3 : (1 <= left)) (PreH4 : (left <= (right + 1 ))) (PreH5 : (0 <= right)) (PreH6 : (right < 30)) (PreH7 : (1 <= pos)) (PreH8 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH9 : (RootsInRange rs left right )) (PreH10 : (left <= pivot)) (PreH11 : (pivot <= right)) (PreH12 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH13 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out_2 )
  **  ((( &( "next" ) )) # Int  |-> retval)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1040_preorder_entail_wit_1 :=
(
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z)  (PreH1 : (left <= right)) (PreH2 : (1 <= left)) (PreH3 : (left <= (right + 1 ))) (PreH4 : (0 <= right)) (PreH5 : (right < 30)) (PreH6 : (1 <= pos)) (PreH7 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH8 : (RootsInRange rs left right )),
  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 old )
|--
  “ (1 <= left) ”
  &&  “ (left <= (right + 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right < 30) ”
  &&  “ (1 <= pos) ”
  &&  “ ((((pos + right ) - left ) + 1 ) <= 30) ”
  &&  “ (RootsInRange rs left right ) ”
  &&  “ (left <= right) ”
  &&  (IntArray.full order 30 old )
  **  (IntArray2.missing_i root left 0 30 30 rs )
  **  (IntArray.missing_i (root + (left * (30 * sizeof(INT)))) right 0 30 ((@Znth (@list Z)) (left) (rs) ((@nil Z))) )
  **  ((((root + (left * (30 * sizeof(INT)))) + (right * sizeof(INT)))) # Int  |-> (MatrixGet (rs) (left) (right)))
) \/
(
forall (rs: (@list (@list Z))) (root: Z) (left: Z) (right: Z) (pos: Z)  (PreH1 : (left <= right)) (PreH2 : (1 <= left)) (PreH3 : (left <= (right + 1 ))) (PreH4 : (0 <= right)) (PreH5 : (right < 30)) (PreH6 : (1 <= pos)) (PreH7 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH8 : (RootsInRange rs left right )),
  (IntArray2.full root 30 30 rs )
|--
  (IntArray2.missing_i root left 0 30 30 rs )
  **  (IntArray.missing_i (root + (left * (30 * sizeof(INT)))) right 0 30 ((@Znth (@list Z)) (left) (rs) ((@nil Z))) )
  **  ((((root + (left * (30 * sizeof(INT)))) + (right * sizeof(INT)))) # Int  |-> (MatrixGet (rs) (left) (right)))
).

Definition p1040_preorder_entail_wit_1_split_goal_spatial :=
forall (rs: (@list (@list Z))) (root: Z) (left: Z) (right: Z) (pos: Z)  (PreH1 : (left <= right)) (PreH2 : (1 <= left)) (PreH3 : (left <= (right + 1 ))) (PreH4 : (0 <= right)) (PreH5 : (right < 30)) (PreH6 : (1 <= pos)) (PreH7 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH8 : (RootsInRange rs left right )),
  (IntArray2.full root 30 30 rs )
|--
  (IntArray2.missing_i root left 0 30 30 rs )
  **  (IntArray.missing_i (root + (left * (30 * sizeof(INT)))) right 0 30 ((@Znth (@list Z)) (left) (rs) ((@nil Z))) )
  **  ((((root + (left * (30 * sizeof(INT)))) + (right * sizeof(INT)))) # Int  |-> (MatrixGet (rs) (left) (right)))
.

Definition p1040_preorder_entail_wit_2 :=
(
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= right)),
  (IntArray.full (root + (left * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (right) ((MatrixGet (rs) (left) (right))) (((@Znth (@list Z)) (left) (rs) ((@nil Z))))) )
  **  (IntArray.full order 30 ((@replace_Znth Z) (pos) ((MatrixGet (rs) (left) (right))) (old)) )
  **  (IntArray2.missing_i root left 0 30 30 rs )
|--
  EX (out: (@list Z)) ,
  “ (1 <= left) ”
  &&  “ (left <= (right + 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right < 30) ”
  &&  “ (1 <= pos) ”
  &&  “ ((((pos + right ) - left ) + 1 ) <= 30) ”
  &&  “ (RootsInRange rs left right ) ”
  &&  “ (left <= (MatrixGet (rs) (left) (right))) ”
  &&  “ ((MatrixGet (rs) (left) (right)) <= right) ”
  &&  “ ((MatrixGet (rs) (left) (right)) = (MatrixGet (rs) (left) (right))) ”
  &&  “ (out = ((@replace_Znth Z) (pos) ((MatrixGet (rs) (left) (right))) (old))) ”
  &&  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
) \/
(
forall (rs: (@list (@list Z))) (root: Z) (left: Z) (right: Z) (pos: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= right)),
  (IntArray.full (root + (left * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (right) ((MatrixGet (rs) (left) (right))) (((@Znth (@list Z)) (left) (rs) ((@nil Z))))) )
  **  (IntArray2.missing_i root left 0 30 30 rs )
|--
  “ ((MatrixGet (rs) (left) (right)) <= right) ”
  &&  “ (left <= (MatrixGet (rs) (left) (right))) ”
  &&  (IntArray2.full root 30 30 rs )
).

Definition p1040_preorder_entail_wit_2_split_goal_1 :=
forall (rs: (@list (@list Z))) (root: Z) (left: Z) (right: Z) (pos: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= right)),
  (IntArray.full (root + (left * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (right) ((MatrixGet (rs) (left) (right))) (((@Znth (@list Z)) (left) (rs) ((@nil Z))))) )
  **  (IntArray2.missing_i root left 0 30 30 rs )
|--
  “ ((MatrixGet (rs) (left) (right)) <= right) ”
.

Definition p1040_preorder_entail_wit_2_split_goal_2 :=
forall (rs: (@list (@list Z))) (root: Z) (left: Z) (right: Z) (pos: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= right)),
  (IntArray.full (root + (left * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (right) ((MatrixGet (rs) (left) (right))) (((@Znth (@list Z)) (left) (rs) ((@nil Z))))) )
  **  (IntArray2.missing_i root left 0 30 30 rs )
|--
  “ (left <= (MatrixGet (rs) (left) (right))) ”
.

Definition p1040_preorder_entail_wit_2_split_goal_spatial :=
forall (rs: (@list (@list Z))) (root: Z) (left: Z) (right: Z) (pos: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= right)),
  (IntArray.full (root + (left * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (right) ((MatrixGet (rs) (left) (right))) (((@Znth (@list Z)) (left) (rs) ((@nil Z))))) )
  **  (IntArray2.missing_i root left 0 30 30 rs )
|--
  (IntArray2.full root 30 30 rs )
.

Definition p1040_preorder_return_wit_1 :=
(
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z) (retval: Z) (out_2: (@list Z)) (retval_2: Z) (out_3: (@list Z))  (PreH1 : (retval_2 = (((retval + right ) - (pivot + 1 ) ) + 1 ))) (PreH2 : (WrittenPreorder rs out_2 out_3 (pivot + 1 ) right retval )) (PreH3 : (retval = ((((pos + 1 ) + (pivot - 1 ) ) - left ) + 1 ))) (PreH4 : (WrittenPreorder rs out out_2 left (pivot - 1 ) (pos + 1 ) )) (PreH5 : (1 <= left)) (PreH6 : (left <= (right + 1 ))) (PreH7 : (0 <= right)) (PreH8 : (right < 30)) (PreH9 : (1 <= pos)) (PreH10 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH11 : (RootsInRange rs left right )) (PreH12 : (left <= pivot)) (PreH13 : (pivot <= right)) (PreH14 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH15 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out_3 )
|--
  EX (out_4: (@list Z)) ,
  “ (retval_2 = (((pos + right ) - left ) + 1 )) ”
  &&  “ (WrittenPreorder rs old out_4 left right pos ) ”
  &&  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out_4 )
) \/
(
forall (rs: (@list (@list Z))) (old: (@list Z)) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z) (retval: Z) (out_2: (@list Z)) (retval_2: Z) (out_3: (@list Z))  (PreH1 : (retval_2 = (((retval + right ) - (pivot + 1 ) ) + 1 ))) (PreH2 : (WrittenPreorder rs out_2 out_3 (pivot + 1 ) right retval )) (PreH3 : (retval = ((((pos + 1 ) + (pivot - 1 ) ) - left ) + 1 ))) (PreH4 : (WrittenPreorder rs out out_2 left (pivot - 1 ) (pos + 1 ) )) (PreH5 : (1 <= left)) (PreH6 : (left <= (right + 1 ))) (PreH7 : (0 <= right)) (PreH8 : (right < 30)) (PreH9 : (1 <= pos)) (PreH10 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH11 : (RootsInRange rs left right )) (PreH12 : (left <= pivot)) (PreH13 : (pivot <= right)) (PreH14 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH15 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  TT && emp 
|--
  “ (WrittenPreorder rs old out_3 left right pos ) ”
  &&  emp
).

Definition p1040_preorder_return_wit_1_split_goal_1 :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z) (retval: Z) (out_2: (@list Z)) (retval_2: Z) (out_3: (@list Z))  (PreH1 : (retval_2 = (((retval + right ) - (pivot + 1 ) ) + 1 ))) (PreH2 : (WrittenPreorder rs out_2 out_3 (pivot + 1 ) right retval )) (PreH3 : (retval = ((((pos + 1 ) + (pivot - 1 ) ) - left ) + 1 ))) (PreH4 : (WrittenPreorder rs out out_2 left (pivot - 1 ) (pos + 1 ) )) (PreH5 : (1 <= left)) (PreH6 : (left <= (right + 1 ))) (PreH7 : (0 <= right)) (PreH8 : (right < 30)) (PreH9 : (1 <= pos)) (PreH10 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH11 : (RootsInRange rs left right )) (PreH12 : (left <= pivot)) (PreH13 : (pivot <= right)) (PreH14 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH15 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  (WrittenPreorder rs old out_3 left right pos )
.

Definition p1040_preorder_return_wit_2 :=
(
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z)  (PreH1 : (left > right)) (PreH2 : (1 <= left)) (PreH3 : (left <= (right + 1 ))) (PreH4 : (0 <= right)) (PreH5 : (right < 30)) (PreH6 : (1 <= pos)) (PreH7 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH8 : (RootsInRange rs left right )),
  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 old )
|--
  EX (out: (@list Z)) ,
  “ (pos = (((pos + right ) - left ) + 1 )) ”
  &&  “ (WrittenPreorder rs old out left right pos ) ”
  &&  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
) \/
(
forall (rs: (@list (@list Z))) (old: (@list Z)) (left: Z) (right: Z) (pos: Z)  (PreH1 : (left > right)) (PreH2 : (1 <= left)) (PreH3 : (left <= (right + 1 ))) (PreH4 : (0 <= right)) (PreH5 : (right < 30)) (PreH6 : (1 <= pos)) (PreH7 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH8 : (RootsInRange rs left right )),
  TT && emp 
|--
  “ (WrittenPreorder rs old old left right pos ) ”
  &&  emp
).

Definition p1040_preorder_return_wit_2_split_goal_1 :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (left: Z) (right: Z) (pos: Z)  (PreH1 : (left > right)) (PreH2 : (1 <= left)) (PreH3 : (left <= (right + 1 ))) (PreH4 : (0 <= right)) (PreH5 : (right < 30)) (PreH6 : (1 <= pos)) (PreH7 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH8 : (RootsInRange rs left right )),
  (WrittenPreorder rs old old left right pos )
.

Definition p1040_preorder_partial_solve_wit_1 :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= right)),
  (IntArray.full order 30 old )
  **  (IntArray2.missing_i root left 0 30 30 rs )
  **  (IntArray.missing_i (root + (left * (30 * sizeof(INT)))) right 0 30 ((@Znth (@list Z)) (left) (rs) ((@nil Z))) )
  **  ((((root + (left * (30 * sizeof(INT)))) + (right * sizeof(INT)))) # Int  |-> (MatrixGet (rs) (left) (right)))
|--
  “ (1 <= left) ”
  &&  “ (left <= (right + 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right < 30) ”
  &&  “ (1 <= pos) ”
  &&  “ ((((pos + right ) - left ) + 1 ) <= 30) ”
  &&  “ (RootsInRange rs left right ) ”
  &&  “ (left <= right) ”
  &&  (((order + (pos * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i order pos 0 30 old )
  **  (IntArray2.missing_i root left 0 30 30 rs )
  **  (IntArray.missing_i (root + (left * (30 * sizeof(INT)))) right 0 30 ((@Znth (@list Z)) (left) (rs) ((@nil Z))) )
  **  ((((root + (left * (30 * sizeof(INT)))) + (right * sizeof(INT)))) # Int  |-> (MatrixGet (rs) (left) (right)))
.

Definition p1040_preorder_partial_solve_wit_2_pure :=
(
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= pivot)) (PreH9 : (pivot <= right)) (PreH10 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH11 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
|--
  “ (RootsInRange rs left (pivot - 1 ) ) ”
) \/
(
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (pivot >= INT_MIN)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (right >= INT_MIN)) (PreH8 : (left >= INT_MIN)) (PreH9 : (1 <= left)) (PreH10 : (left <= (right + 1 ))) (PreH11 : (0 <= right)) (PreH12 : (right < 30)) (PreH13 : (1 <= pos)) (PreH14 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH15 : (RootsInRange rs left right )) (PreH16 : (left <= pivot)) (PreH17 : (pivot <= right)) (PreH18 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH19 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
|--
  “ (RootsInRange rs left (pivot - 1 ) ) ”
).

Definition p1040_preorder_partial_solve_wit_2_pure_split_goal_1 :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (pivot >= INT_MIN)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (right >= INT_MIN)) (PreH8 : (left >= INT_MIN)) (PreH9 : (1 <= left)) (PreH10 : (left <= (right + 1 ))) (PreH11 : (0 <= right)) (PreH12 : (right < 30)) (PreH13 : (1 <= pos)) (PreH14 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH15 : (RootsInRange rs left right )) (PreH16 : (left <= pivot)) (PreH17 : (pivot <= right)) (PreH18 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH19 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
|--
  “ (RootsInRange rs left (pivot - 1 ) ) ”
.

Definition p1040_preorder_partial_solve_wit_2_aux :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= (right + 1 ))) (PreH3 : (0 <= right)) (PreH4 : (right < 30)) (PreH5 : (1 <= pos)) (PreH6 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH7 : (RootsInRange rs left right )) (PreH8 : (left <= pivot)) (PreH9 : (pivot <= right)) (PreH10 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH11 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
|--
  “ (1 <= left) ”
  &&  “ (left <= ((pivot - 1 ) + 1 )) ”
  &&  “ (0 <= (pivot - 1 )) ”
  &&  “ ((pivot - 1 ) < 30) ”
  &&  “ (1 <= (pos + 1 )) ”
  &&  “ (((((pos + 1 ) + (pivot - 1 ) ) - left ) + 1 ) <= 30) ”
  &&  “ (RootsInRange rs left (pivot - 1 ) ) ”
  &&  “ (1 <= left) ”
  &&  “ (left <= (right + 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right < 30) ”
  &&  “ (1 <= pos) ”
  &&  “ ((((pos + right ) - left ) + 1 ) <= 30) ”
  &&  “ (RootsInRange rs left right ) ”
  &&  “ (left <= pivot) ”
  &&  “ (pivot <= right) ”
  &&  “ (pivot = (MatrixGet (rs) (left) (right))) ”
  &&  “ (out = ((@replace_Znth Z) (pos) (pivot) (old))) ”
  &&  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
.

Definition p1040_preorder_partial_solve_wit_2 := p1040_preorder_partial_solve_wit_2_pure -> p1040_preorder_partial_solve_wit_2_aux.

Definition p1040_preorder_partial_solve_wit_3_pure :=
(
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z) (retval: Z) (out_2: (@list Z))  (PreH1 : (retval = ((((pos + 1 ) + (pivot - 1 ) ) - left ) + 1 ))) (PreH2 : (WrittenPreorder rs out out_2 left (pivot - 1 ) (pos + 1 ) )) (PreH3 : (1 <= left)) (PreH4 : (left <= (right + 1 ))) (PreH5 : (0 <= right)) (PreH6 : (right < 30)) (PreH7 : (1 <= pos)) (PreH8 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH9 : (RootsInRange rs left right )) (PreH10 : (left <= pivot)) (PreH11 : (pivot <= right)) (PreH12 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH13 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out_2 )
  **  ((( &( "next" ) )) # Int  |-> retval)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (RootsInRange rs (pivot + 1 ) right ) ”
) \/
(
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z) (retval: Z) (out_2: (@list Z))  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (right >= INT_MIN)) (PreH9 : (left >= INT_MIN)) (PreH10 : (retval >= INT_MIN)) (PreH11 : (retval = ((((pos + 1 ) + (pivot - 1 ) ) - left ) + 1 ))) (PreH12 : (WrittenPreorder rs out out_2 left (pivot - 1 ) (pos + 1 ) )) (PreH13 : (1 <= left)) (PreH14 : (left <= (right + 1 ))) (PreH15 : (0 <= right)) (PreH16 : (right < 30)) (PreH17 : (1 <= pos)) (PreH18 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH19 : (RootsInRange rs left right )) (PreH20 : (left <= pivot)) (PreH21 : (pivot <= right)) (PreH22 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH23 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out_2 )
  **  ((( &( "next" ) )) # Int  |-> retval)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (RootsInRange rs (pivot + 1 ) right ) ”
).

Definition p1040_preorder_partial_solve_wit_3_pure_split_goal_1 :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z) (retval: Z) (out_2: (@list Z))  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (right <= INT_MAX)) (PreH4 : (left <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (right >= INT_MIN)) (PreH9 : (left >= INT_MIN)) (PreH10 : (retval >= INT_MIN)) (PreH11 : (retval = ((((pos + 1 ) + (pivot - 1 ) ) - left ) + 1 ))) (PreH12 : (WrittenPreorder rs out out_2 left (pivot - 1 ) (pos + 1 ) )) (PreH13 : (1 <= left)) (PreH14 : (left <= (right + 1 ))) (PreH15 : (0 <= right)) (PreH16 : (right < 30)) (PreH17 : (1 <= pos)) (PreH18 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH19 : (RootsInRange rs left right )) (PreH20 : (left <= pivot)) (PreH21 : (pivot <= right)) (PreH22 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH23 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out_2 )
  **  ((( &( "next" ) )) # Int  |-> retval)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
|--
  “ (RootsInRange rs (pivot + 1 ) right ) ”
.

Definition p1040_preorder_partial_solve_wit_3_aux :=
forall (rs: (@list (@list Z))) (old: (@list Z)) (root: Z) (order: Z) (left: Z) (right: Z) (pos: Z) (out: (@list Z)) (pivot: Z) (retval: Z) (out_2: (@list Z))  (PreH1 : (retval = ((((pos + 1 ) + (pivot - 1 ) ) - left ) + 1 ))) (PreH2 : (WrittenPreorder rs out out_2 left (pivot - 1 ) (pos + 1 ) )) (PreH3 : (1 <= left)) (PreH4 : (left <= (right + 1 ))) (PreH5 : (0 <= right)) (PreH6 : (right < 30)) (PreH7 : (1 <= pos)) (PreH8 : ((((pos + right ) - left ) + 1 ) <= 30)) (PreH9 : (RootsInRange rs left right )) (PreH10 : (left <= pivot)) (PreH11 : (pivot <= right)) (PreH12 : (pivot = (MatrixGet (rs) (left) (right)))) (PreH13 : (out = ((@replace_Znth Z) (pos) (pivot) (old)))),
  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out_2 )
|--
  “ (1 <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= (right + 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right < 30) ”
  &&  “ (1 <= retval) ”
  &&  “ ((((retval + right ) - (pivot + 1 ) ) + 1 ) <= 30) ”
  &&  “ (RootsInRange rs (pivot + 1 ) right ) ”
  &&  “ (retval = ((((pos + 1 ) + (pivot - 1 ) ) - left ) + 1 )) ”
  &&  “ (WrittenPreorder rs out out_2 left (pivot - 1 ) (pos + 1 ) ) ”
  &&  “ (1 <= left) ”
  &&  “ (left <= (right + 1 )) ”
  &&  “ (0 <= right) ”
  &&  “ (right < 30) ”
  &&  “ (1 <= pos) ”
  &&  “ ((((pos + right ) - left ) + 1 ) <= 30) ”
  &&  “ (RootsInRange rs left right ) ”
  &&  “ (left <= pivot) ”
  &&  “ (pivot <= right) ”
  &&  “ (pivot = (MatrixGet (rs) (left) (right))) ”
  &&  “ (out = ((@replace_Znth Z) (pos) (pivot) (old))) ”
  &&  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out_2 )
.

Definition p1040_preorder_partial_solve_wit_3 := p1040_preorder_partial_solve_wit_3_pure -> p1040_preorder_partial_solve_wit_3_aux.

(*----- Function P1040 -----*)

Definition P1040_safety_wit_1 :=
forall (ws: (@list Z)) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_2 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (BuiltIntervals ws ss rs n 1 i )),
  (IntArray.full (root + (i * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (i) (i) (((@replace_Znth Z) (i) ((MatrixGet (rs) (i) (i))) (((@Znth (@list Z)) (i) (rs) ((@nil Z))))))) )
  **  (UIntArray.full (score + (i * (30 * sizeof(UINT)))) 30 ((@replace_Znth Z) (i) ((unsigned_last_nbits ((Znth i ws 0)) (32))) (((@replace_Znth Z) (i) ((MatrixGet (ss) (i) (i))) (((@Znth (@list Z)) (i) (ss) ((@nil Z))))))) )
  **  (IntArray.full weight 30 ws )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray2.missing_i score i 0 30 30 ss )
  **  (IntArray2.missing_i root i 0 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition P1040_safety_wit_3 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (BuiltIntervals ws ss rs n 1 i )),
  (IntArray.full (root + (i * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (i) (i) (((@replace_Znth Z) (i) ((MatrixGet (rs) (i) (i))) (((@Znth (@list Z)) (i) (rs) ((@nil Z))))))) )
  **  (UIntArray.full (score + (i * (30 * sizeof(UINT)))) 30 ((@replace_Znth Z) (i) ((unsigned_last_nbits ((Znth i ws 0)) (32))) (((@replace_Znth Z) (i) ((MatrixGet (ss) (i) (i))) (((@Znth (@list Z)) (i) (ss) ((@nil Z))))))) )
  **  (IntArray.full weight 30 ws )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray2.missing_i score i 0 30 30 ss )
  **  (IntArray2.missing_i root i 0 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_4 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (BuiltIntervals ws ss rs n 1 i )),
  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition P1040_safety_wit_5 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z)  (PreH1 : (length <= n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= (n + 1 ))) (PreH8 : (BuiltIntervals ws ss rs n length 1 )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_6 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left <= ((n - length ) + 2 ))) (PreH9 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (((left + length ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left + length ) - 1 )) ”
.

Definition P1040_safety_wit_7 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left <= ((n - length ) + 2 ))) (PreH9 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ ((left + length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + length )) ”
.

Definition P1040_safety_wit_8 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left <= ((n - length ) + 2 ))) (PreH9 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_9 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (((left + length ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left + length ) - 1 )) ”
.

Definition P1040_safety_wit_10 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ ((left + length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + length )) ”
.

Definition P1040_safety_wit_11 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_12 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "best" ) )) # UInt  |->_)
  **  ((( &( "right" ) )) # Int  |-> ((left + length ) - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1040_safety_wit_13 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (pivot: Z) (best: Z) (best_root: Z)  (PreH1 : (pivot <= right)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (left <= pivot)) (PreH13 : (pivot <= (right + 1 ))) (PreH14 : (0 <= best)) (PreH15 : (best <= 4000000000)) (PreH16 : (RootPrefix ws ss left right pivot best best_root )) (PreH17 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "left_score" ) )) # UInt  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "best" ) )) # UInt  |-> best)
  **  ((( &( "best_root" ) )) # Int  |-> best_root)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_14 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (pivot: Z) (best: Z) (best_root: Z)  (PreH1 : (pivot <= right)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (left <= pivot)) (PreH13 : (pivot <= (right + 1 ))) (PreH14 : (0 <= best)) (PreH15 : (best <= 4000000000)) (PreH16 : (RootPrefix ws ss left right pivot best best_root )) (PreH17 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "right_score" ) )) # UInt  |->_)
  **  ((( &( "left_score" ) )) # UInt  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "best" ) )) # UInt  |-> best)
  **  ((( &( "best_root" ) )) # Int  |-> best_root)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_15 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= n)) (PreH10 : (right = ((left + length ) - 1 ))) (PreH11 : (0 <= best)) (PreH12 : (best <= 4000000000)) (PreH13 : (RootPrefix ws ss left right pivot best best_root )) (PreH14 : (BuiltIntervals ws ss rs n length left )) (PreH15 : (left < pivot)) (PreH16 : (pivot <= right)) (PreH17 : (left_score = 1)) (PreH18 : (right_score = 1)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> best)
  **  ((( &( "best_root" ) )) # Int  |-> best_root)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "left_score" ) )) # UInt  |-> left_score)
  **  ((( &( "right_score" ) )) # UInt  |-> right_score)
  **  (UIntArray2.missing_i score left 0 30 30 ss )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) (pivot - 1 ) 0 30 ((@Znth (@list Z)) (left) (ss) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + ((pivot - 1 ) * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (left) ((pivot - 1 ))))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ ((pivot - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot - 1 )) ”
.

Definition P1040_safety_wit_16 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= n)) (PreH10 : (right = ((left + length ) - 1 ))) (PreH11 : (0 <= best)) (PreH12 : (best <= 4000000000)) (PreH13 : (RootPrefix ws ss left right pivot best best_root )) (PreH14 : (BuiltIntervals ws ss rs n length left )) (PreH15 : (left < pivot)) (PreH16 : (pivot <= right)) (PreH17 : (left_score = 1)) (PreH18 : (right_score = 1)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> best)
  **  ((( &( "best_root" ) )) # Int  |-> best_root)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "left_score" ) )) # UInt  |-> left_score)
  **  ((( &( "right_score" ) )) # UInt  |-> right_score)
  **  (UIntArray2.missing_i score left 0 30 30 ss )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) (pivot - 1 ) 0 30 ((@Znth (@list Z)) (left) (ss) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + ((pivot - 1 ) * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (left) ((pivot - 1 ))))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_17 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (pivot: Z) (best: Z) (best_root: Z)  (PreH1 : (pivot >= right)) (PreH2 : (left >= pivot)) (PreH3 : (pivot <= right)) (PreH4 : (1 <= n)) (PreH5 : (n < 30)) (PreH6 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH7 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH8 : (2 <= length)) (PreH9 : (length <= n)) (PreH10 : (1 <= left)) (PreH11 : (left < right)) (PreH12 : (right <= n)) (PreH13 : (right = ((left + length ) - 1 ))) (PreH14 : (left <= pivot)) (PreH15 : (pivot <= (right + 1 ))) (PreH16 : (0 <= best)) (PreH17 : (best <= 4000000000)) (PreH18 : (RootPrefix ws ss left right pivot best best_root )) (PreH19 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "right_score" ) )) # UInt  |-> 1)
  **  ((( &( "left_score" ) )) # UInt  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "best" ) )) # UInt  |-> best)
  **  ((( &( "best_root" ) )) # Int  |-> best_root)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ False ”
.

Definition P1040_safety_wit_18 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= n)) (PreH10 : (right = ((left + length ) - 1 ))) (PreH11 : (0 <= best)) (PreH12 : (best <= 4000000000)) (PreH13 : (RootPrefix ws ss left right pivot best best_root )) (PreH14 : (BuiltIntervals ws ss rs n length left )) (PreH15 : (left <= pivot)) (PreH16 : (pivot < right)) (PreH17 : (right_score = 1)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> best)
  **  ((( &( "best_root" ) )) # Int  |-> best_root)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "right_score" ) )) # UInt  |-> right_score)
  **  ((( &( "left_score" ) )) # UInt  |-> left_score)
  **  (UIntArray2.missing_i score (pivot + 1 ) 0 30 30 ss )
  **  (UIntArray.missing_i (score + ((pivot + 1 ) * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) ((pivot + 1 )) (ss) ((@nil Z))) )
  **  ((((score + ((pivot + 1 ) * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) ((pivot + 1 )) (right)))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition P1040_safety_wit_19 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= n)) (PreH10 : (right = ((left + length ) - 1 ))) (PreH11 : (0 <= best)) (PreH12 : (best <= 4000000000)) (PreH13 : (RootPrefix ws ss left right pivot best best_root )) (PreH14 : (BuiltIntervals ws ss rs n length left )) (PreH15 : (left <= pivot)) (PreH16 : (pivot < right)) (PreH17 : (right_score = 1)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> best)
  **  ((( &( "best_root" ) )) # Int  |-> best_root)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "right_score" ) )) # UInt  |-> right_score)
  **  ((( &( "left_score" ) )) # UInt  |-> left_score)
  **  (UIntArray2.missing_i score (pivot + 1 ) 0 30 30 ss )
  **  (UIntArray.missing_i (score + ((pivot + 1 ) * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) ((pivot + 1 )) (ss) ((@nil Z))) )
  **  ((((score + ((pivot + 1 ) * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) ((pivot + 1 )) (right)))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_20 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  (IntArray.full weight 30 ws )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)))
  **  ((( &( "best_root" ) )) # Int  |-> pivot)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition P1040_safety_wit_21 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  (IntArray.full weight 30 ws )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)))
  **  ((( &( "best_root" ) )) # Int  |-> pivot)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_22 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (pivot >= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (IntArray.full weight 30 ws )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> (unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)))
  **  ((( &( "best_root" ) )) # Int  |-> pivot)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition P1040_safety_wit_23 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (pivot >= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (IntArray.full weight 30 ws )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> (unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)))
  **  ((( &( "best_root" ) )) # Int  |-> pivot)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_24 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  (IntArray.full weight 30 ws )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> best)
  **  ((( &( "best_root" ) )) # Int  |-> best_root)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition P1040_safety_wit_25 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  (IntArray.full weight 30 ws )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> best)
  **  ((( &( "best_root" ) )) # Int  |-> best_root)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_26 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= best)) (PreH2 : (pivot >= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (IntArray.full weight 30 ws )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> best)
  **  ((( &( "best_root" ) )) # Int  |-> best_root)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition P1040_safety_wit_27 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= best)) (PreH2 : (pivot >= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (IntArray.full weight 30 ws )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "best" ) )) # UInt  |-> best)
  **  ((( &( "best_root" ) )) # Int  |-> best_root)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_28 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= n)) (PreH10 : (right = ((left + length ) - 1 ))) (PreH11 : (0 <= best)) (PreH12 : (best <= 4000000000)) (PreH13 : (RootPrefix ws ss left right (right + 1 ) best best_root )) (PreH14 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (UIntArray2.missing_i score left 0 30 30 ss )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) (left) (ss) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> best)
  **  (IntArray2.missing_i root left 0 30 30 rs )
  **  (IntArray.missing_i (root + (left * (30 * sizeof(INT)))) right 0 30 ((@Znth (@list Z)) (left) (rs) ((@nil Z))) )
  **  ((((root + (left * (30 * sizeof(INT)))) + (right * sizeof(INT)))) # Int  |-> best_root)
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ ((left + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + 1 )) ”
.

Definition P1040_safety_wit_29 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= n)) (PreH10 : (right = ((left + length ) - 1 ))) (PreH11 : (0 <= best)) (PreH12 : (best <= 4000000000)) (PreH13 : (RootPrefix ws ss left right (right + 1 ) best best_root )) (PreH14 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (UIntArray2.missing_i score left 0 30 30 ss )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) (left) (ss) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> best)
  **  (IntArray2.missing_i root left 0 30 30 rs )
  **  (IntArray.missing_i (root + (left * (30 * sizeof(INT)))) right 0 30 ((@Znth (@list Z)) (left) (rs) ((@nil Z))) )
  **  ((((root + (left * (30 * sizeof(INT)))) + (right * sizeof(INT)))) # Int  |-> best_root)
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_30 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ ((length + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (length + 1 )) ”
.

Definition P1040_safety_wit_31 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_32 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z)))  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (BuiltIntervals ws ss rs n (n + 1 ) 1 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  (UIntArray2.missing_i score 1 0 30 30 ss )
  **  (UIntArray.missing_i (score + (1 * (30 * sizeof(UINT)))) n 0 30 ((@Znth (@list Z)) (1) (ss) ((@nil Z))) )
  **  ((((score + (1 * (30 * sizeof(UINT)))) + (n * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (1) (n)))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_33 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z)))  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (BuiltIntervals ws ss rs n (n + 1 ) 1 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  (UIntArray2.missing_i score 1 0 30 30 ss )
  **  (UIntArray.missing_i (score + (1 * (30 * sizeof(UINT)))) n 0 30 ((@Znth (@list Z)) (1) (ss) ((@nil Z))) )
  **  ((((score + (1 * (30 * sizeof(UINT)))) + (n * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (1) (n)))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_safety_wit_34 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (retval: Z) (out: (@list Z))  (PreH1 : (retval = (((1 + n ) - 1 ) + 1 ))) (PreH2 : (WrittenPreorder rs os out 1 n 1 )) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (BuiltIntervals ws ss rs n (n + 1 ) 1 )),
  (UIntArray.full (score + (1 * (30 * sizeof(UINT)))) 30 ((@replace_Znth Z) (n) ((MatrixGet (ss) (1) (n))) (((@Znth (@list Z)) (1) (ss) ((@nil Z))))) )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  (UIntArray2.missing_i score 1 0 30 30 ss )
  **  (IntArray.full weight 30 ws )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1040_entail_wit_1 :=
(
forall (ws: (@list Z)) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n 1 1 ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))),
  TT && emp 
|--
  “ (BuiltIntervals ws ss rs n 1 1 ) ”
  &&  emp
).

Definition P1040_entail_wit_1_split_goal_1 :=
forall (ws: (@list Z)) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))),
  (BuiltIntervals ws ss rs n 1 1 )
.

Definition P1040_entail_wit_2 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (BuiltIntervals ws ss rs n 1 i )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n 1 i ) ”
  &&  (UIntArray2.missing_i score i 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + (i * (30 * sizeof(UINT)))) i 0 30 ((@Znth (@list Z)) (i) (ss_2) ((@nil Z))) )
  **  ((((score + (i * (30 * sizeof(UINT)))) + (i * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) (i) (i)))
  **  (IntArray2.missing_i root i 0 30 30 rs_2 )
  **  (IntArray.missing_i (root + (i * (30 * sizeof(INT)))) i 0 30 ((@Znth (@list Z)) (i) (rs_2) ((@nil Z))) )
  **  ((((root + (i * (30 * sizeof(INT)))) + (i * sizeof(INT)))) # Int  |-> (MatrixGet (rs_2) (i) (i)))
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (score: Z) (root: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (BuiltIntervals ws ss rs n 1 i )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n 1 i ) ”
  &&  (UIntArray2.missing_i score i 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + (i * (30 * sizeof(UINT)))) i 0 30 ((@Znth (@list Z)) (i) (ss_2) ((@nil Z))) )
  **  ((((score + (i * (30 * sizeof(UINT)))) + (i * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) (i) (i)))
  **  (IntArray2.missing_i root i 0 30 30 rs_2 )
  **  (IntArray.missing_i (root + (i * (30 * sizeof(INT)))) i 0 30 ((@Znth (@list Z)) (i) (rs_2) ((@nil Z))) )
  **  ((((root + (i * (30 * sizeof(INT)))) + (i * sizeof(INT)))) # Int  |-> (MatrixGet (rs_2) (i) (i)))
).

Definition P1040_entail_wit_3 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (BuiltIntervals ws ss rs n 1 i )),
  (IntArray.full (root + (i * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (i) (i) (((@replace_Znth Z) (i) ((MatrixGet (rs) (i) (i))) (((@Znth (@list Z)) (i) (rs) ((@nil Z))))))) )
  **  (UIntArray.full (score + (i * (30 * sizeof(UINT)))) 30 ((@replace_Znth Z) (i) ((unsigned_last_nbits ((Znth i ws 0)) (32))) (((@replace_Znth Z) (i) ((MatrixGet (ss) (i) (i))) (((@Znth (@list Z)) (i) (ss) ((@nil Z))))))) )
  **  (IntArray.full weight 30 ws )
  **  (UIntArray2.missing_i score i 0 30 30 ss )
  **  (IntArray2.missing_i root i 0 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n 1 (i + 1 ) ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (score: Z) (root: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (BuiltIntervals ws ss rs n 1 i )),
  (IntArray.full (root + (i * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (i) (i) (((@replace_Znth Z) (i) ((MatrixGet (rs) (i) (i))) (((@Znth (@list Z)) (i) (rs) ((@nil Z))))))) )
  **  (UIntArray.full (score + (i * (30 * sizeof(UINT)))) 30 ((@replace_Znth Z) (i) ((unsigned_last_nbits ((Znth i ws 0)) (32))) (((@replace_Znth Z) (i) ((MatrixGet (ss) (i) (i))) (((@Znth (@list Z)) (i) (ss) ((@nil Z))))))) )
  **  (UIntArray2.missing_i score i 0 30 30 ss )
  **  (IntArray2.missing_i root i 0 30 30 rs )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n 1 (i + 1 ) ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
).

Definition P1040_entail_wit_4 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (BuiltIntervals ws ss rs n 1 i )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= (n + 1 )) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n 2 1 ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (BuiltIntervals ws ss rs n 1 i )),
  TT && emp 
|--
  “ (BuiltIntervals ws ss rs n 2 1 ) ”
  &&  emp
).

Definition P1040_entail_wit_4_split_goal_1 :=
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1 ))) (PreH8 : (BuiltIntervals ws ss rs n 1 i )),
  (BuiltIntervals ws ss rs n 2 1 )
.

Definition P1040_entail_wit_5 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z)  (PreH1 : (length <= n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= (n + 1 ))) (PreH8 : (BuiltIntervals ws ss rs n length 1 )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= ((n - length ) + 2 )) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length 1 ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
.

Definition P1040_entail_wit_6 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < ((left + length ) - 1 )) ”
  &&  “ (((left + length ) - 1 ) <= n) ”
  &&  “ (((left + length ) - 1 ) = ((left + length ) - 1 )) ”
  &&  “ (left <= left) ”
  &&  “ (left <= (((left + length ) - 1 ) + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left ((left + length ) - 1 ) left 0 left ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  TT && emp 
|--
  “ (RootPrefix ws ss left ((left + length ) - 1 ) left 0 left ) ”
  &&  emp
).

Definition P1040_entail_wit_6_split_goal_1 :=
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  (RootPrefix ws ss left ((left + length ) - 1 ) left 0 left )
.

Definition P1040_entail_wit_7 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (pivot: Z) (best: Z) (best_root: Z)  (PreH1 : (left < pivot)) (PreH2 : (pivot <= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (left <= pivot)) (PreH14 : (pivot <= (right + 1 ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 4000000000)) (PreH17 : (RootPrefix ws ss left right pivot best best_root )) (PreH18 : (BuiltIntervals ws ss rs n length left )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  “ (left < pivot) ”
  &&  “ (pivot <= right) ”
  &&  “ (1 = 1) ”
  &&  “ (1 = 1) ”
  &&  (UIntArray2.missing_i score left 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) (pivot - 1 ) 0 30 ((@Znth (@list Z)) (left) (ss_2) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + ((pivot - 1 ) * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) (left) ((pivot - 1 ))))
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (score: Z) (root: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (pivot: Z) (best: Z) (best_root: Z)  (PreH1 : (left < pivot)) (PreH2 : (pivot <= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (left <= pivot)) (PreH14 : (pivot <= (right + 1 ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 4000000000)) (PreH17 : (RootPrefix ws ss left right pivot best best_root )) (PreH18 : (BuiltIntervals ws ss rs n length left )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  “ (left < pivot) ”
  &&  “ (pivot <= right) ”
  &&  (UIntArray2.missing_i score left 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) (pivot - 1 ) 0 30 ((@Znth (@list Z)) (left) (ss_2) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + ((pivot - 1 ) * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) (left) ((pivot - 1 ))))
  **  (IntArray2.full root 30 30 rs_2 )
).

Definition P1040_entail_wit_8 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= n)) (PreH10 : (right = ((left + length ) - 1 ))) (PreH11 : (0 <= best)) (PreH12 : (best <= 4000000000)) (PreH13 : (RootPrefix ws ss left right pivot best best_root )) (PreH14 : (BuiltIntervals ws ss rs n length left )) (PreH15 : (left < pivot)) (PreH16 : (pivot <= right)) (PreH17 : (left_score = 1)) (PreH18 : (right_score = 1)),
  (UIntArray2.missing_i score left 0 30 30 ss )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) (pivot - 1 ) 0 30 ((@Znth (@list Z)) (left) (ss) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + ((pivot - 1 ) * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (left) ((pivot - 1 ))))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  “ (left < pivot) ”
  &&  “ (pivot <= right) ”
  &&  “ (right_score = 1) ”
  &&  “ ((MatrixGet (ss) (left) ((pivot - 1 ))) = (ChildScore (ss_2) (left) ((pivot - 1 )))) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (score: Z) (root: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((MatrixGet (ss) (left) ((pivot - 1 ))) <= UINT_MAX)) (PreH2 : ((MatrixGet (ss) (left) ((pivot - 1 ))) >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (left_score = 1)) (PreH20 : (right_score = 1)),
  (UIntArray2.missing_i score left 0 30 30 ss )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) (pivot - 1 ) 0 30 ((@Znth (@list Z)) (left) (ss) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + ((pivot - 1 ) * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (left) ((pivot - 1 ))))
  **  (IntArray2.full root 30 30 rs )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  “ (left < pivot) ”
  &&  “ (pivot <= right) ”
  &&  “ (right_score = 1) ”
  &&  “ ((MatrixGet (ss) (left) ((pivot - 1 ))) = (ChildScore (ss_2) (left) ((pivot - 1 )))) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
).

Definition P1040_entail_wit_9_1 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : (pivot < right)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left < pivot)) (PreH17 : (pivot <= right)) (PreH18 : (right_score = 1)) (PreH19 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  “ (left <= pivot) ”
  &&  “ (pivot < right) ”
  &&  “ (right_score = 1) ”
  &&  “ (left_score = (ChildScore (ss_2) (left) ((pivot - 1 )))) ”
  &&  (UIntArray2.missing_i score (pivot + 1 ) 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + ((pivot + 1 ) * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) ((pivot + 1 )) (ss_2) ((@nil Z))) )
  **  ((((score + ((pivot + 1 ) * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) ((pivot + 1 )) (right)))
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (score: Z) (root: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : (pivot < right)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left < pivot)) (PreH17 : (pivot <= right)) (PreH18 : (right_score = 1)) (PreH19 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  “ (left <= pivot) ”
  &&  “ (pivot < right) ”
  &&  “ (right_score = 1) ”
  &&  “ (left_score = (ChildScore (ss_2) (left) ((pivot - 1 )))) ”
  &&  (UIntArray2.missing_i score (pivot + 1 ) 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + ((pivot + 1 ) * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) ((pivot + 1 )) (ss_2) ((@nil Z))) )
  **  ((((score + ((pivot + 1 ) * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) ((pivot + 1 )) (right)))
  **  (IntArray2.full root 30 30 rs_2 )
).

Definition P1040_entail_wit_9_2 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (pivot: Z) (best: Z) (best_root: Z)  (PreH1 : (pivot < right)) (PreH2 : (left >= pivot)) (PreH3 : (pivot <= right)) (PreH4 : (1 <= n)) (PreH5 : (n < 30)) (PreH6 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH7 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH8 : (2 <= length)) (PreH9 : (length <= n)) (PreH10 : (1 <= left)) (PreH11 : (left < right)) (PreH12 : (right <= n)) (PreH13 : (right = ((left + length ) - 1 ))) (PreH14 : (left <= pivot)) (PreH15 : (pivot <= (right + 1 ))) (PreH16 : (0 <= best)) (PreH17 : (best <= 4000000000)) (PreH18 : (RootPrefix ws ss left right pivot best best_root )) (PreH19 : (BuiltIntervals ws ss rs n length left )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  “ (left <= pivot) ”
  &&  “ (pivot < right) ”
  &&  “ (1 = 1) ”
  &&  “ (1 = (ChildScore (ss_2) (left) ((pivot - 1 )))) ”
  &&  (UIntArray2.missing_i score (pivot + 1 ) 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + ((pivot + 1 ) * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) ((pivot + 1 )) (ss_2) ((@nil Z))) )
  **  ((((score + ((pivot + 1 ) * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) ((pivot + 1 )) (right)))
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (score: Z) (root: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (pivot: Z) (best: Z) (best_root: Z)  (PreH1 : (pivot < right)) (PreH2 : (left >= pivot)) (PreH3 : (pivot <= right)) (PreH4 : (1 <= n)) (PreH5 : (n < 30)) (PreH6 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH7 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH8 : (2 <= length)) (PreH9 : (length <= n)) (PreH10 : (1 <= left)) (PreH11 : (left < right)) (PreH12 : (right <= n)) (PreH13 : (right = ((left + length ) - 1 ))) (PreH14 : (left <= pivot)) (PreH15 : (pivot <= (right + 1 ))) (PreH16 : (0 <= best)) (PreH17 : (best <= 4000000000)) (PreH18 : (RootPrefix ws ss left right pivot best best_root )) (PreH19 : (BuiltIntervals ws ss rs n length left )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  “ (left <= pivot) ”
  &&  “ (pivot < right) ”
  &&  “ (1 = (ChildScore (ss_2) (left) ((pivot - 1 )))) ”
  &&  (UIntArray2.missing_i score (pivot + 1 ) 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + ((pivot + 1 ) * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) ((pivot + 1 )) (ss_2) ((@nil Z))) )
  **  ((((score + ((pivot + 1 ) * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) ((pivot + 1 )) (right)))
  **  (IntArray2.full root 30 30 rs_2 )
).

Definition P1040_entail_wit_10 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= n)) (PreH10 : (right = ((left + length ) - 1 ))) (PreH11 : (0 <= best)) (PreH12 : (best <= 4000000000)) (PreH13 : (RootPrefix ws ss left right pivot best best_root )) (PreH14 : (BuiltIntervals ws ss rs n length left )) (PreH15 : (left <= pivot)) (PreH16 : (pivot < right)) (PreH17 : (right_score = 1)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (UIntArray2.missing_i score (pivot + 1 ) 0 30 30 ss )
  **  (UIntArray.missing_i (score + ((pivot + 1 ) * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) ((pivot + 1 )) (ss) ((@nil Z))) )
  **  ((((score + ((pivot + 1 ) * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) ((pivot + 1 )) (right)))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  “ (left <= pivot) ”
  &&  “ (pivot < right) ”
  &&  “ (left_score = (ChildScore (ss_2) (left) ((pivot - 1 )))) ”
  &&  “ ((MatrixGet (ss) ((pivot + 1 )) (right)) = (ChildScore (ss_2) ((pivot + 1 )) (right))) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (score: Z) (root: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((MatrixGet (ss) ((pivot + 1 )) (right)) <= UINT_MAX)) (PreH2 : ((MatrixGet (ss) ((pivot + 1 )) (right)) >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left <= pivot)) (PreH18 : (pivot < right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (UIntArray2.missing_i score (pivot + 1 ) 0 30 30 ss )
  **  (UIntArray.missing_i (score + ((pivot + 1 ) * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) ((pivot + 1 )) (ss) ((@nil Z))) )
  **  ((((score + ((pivot + 1 ) * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) ((pivot + 1 )) (right)))
  **  (IntArray2.full root 30 30 rs )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  “ (left <= pivot) ”
  &&  “ (pivot < right) ”
  &&  “ (left_score = (ChildScore (ss_2) (left) ((pivot - 1 )))) ”
  &&  “ ((MatrixGet (ss) ((pivot + 1 )) (right)) = (ChildScore (ss_2) ((pivot + 1 )) (right))) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
).

Definition P1040_entail_wit_11_1 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  (IntArray.full weight 30 ws )
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (left <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= (right + 1 )) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right (pivot + 1 ) (unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) pivot ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  TT && emp 
|--
  “ (RootPrefix ws ss left ((left + length ) - 1 ) (pivot + 1 ) (unsigned_last_nbits (((unsigned_last_nbits ((left_score * (ChildScore (ss) ((pivot + 1 )) (((left + length ) - 1 ))) )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) pivot ) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * (ChildScore (ss) ((pivot + 1 )) (((left + length ) - 1 ))) )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= 4000000000) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((left_score * (ChildScore (ss) ((pivot + 1 )) (((left + length ) - 1 ))) )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32))) ”
  &&  emp
).

Definition P1040_entail_wit_11_1_split_goal_1 :=
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  (RootPrefix ws ss left ((left + length ) - 1 ) (pivot + 1 ) (unsigned_last_nbits (((unsigned_last_nbits ((left_score * (ChildScore (ss) ((pivot + 1 )) (((left + length ) - 1 ))) )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) pivot )
.

Definition P1040_entail_wit_11_1_split_goal_2 :=
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * (ChildScore (ss) ((pivot + 1 )) (((left + length ) - 1 ))) )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= 4000000000)
.

Definition P1040_entail_wit_11_1_split_goal_3 :=
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((left_score * (ChildScore (ss) ((pivot + 1 )) (((left + length ) - 1 ))) )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)))
.

Definition P1040_entail_wit_11_2 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (pivot >= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (IntArray.full weight 30 ws )
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (left <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= (right + 1 )) ”
  &&  “ (0 <= (unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right (pivot + 1 ) (unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) pivot ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (pivot >= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  TT && emp 
|--
  “ (RootPrefix ws ss left ((left + length ) - 1 ) (pivot + 1 ) (unsigned_last_nbits (((left_score * 1 ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) pivot ) ”
  &&  “ ((unsigned_last_nbits (((left_score * 1 ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= 4000000000) ”
  &&  emp
).

Definition P1040_entail_wit_11_2_split_goal_1 :=
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (pivot >= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (RootPrefix ws ss left ((left + length ) - 1 ) (pivot + 1 ) (unsigned_last_nbits (((left_score * 1 ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) pivot )
.

Definition P1040_entail_wit_11_2_split_goal_2 :=
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) > best)) (PreH2 : (pivot >= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  ((unsigned_last_nbits (((left_score * 1 ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= 4000000000)
.

Definition P1040_entail_wit_11_3 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  (IntArray.full weight 30 ws )
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (left <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= (right + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right (pivot + 1 ) best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  TT && emp 
|--
  “ (RootPrefix ws ss left ((left + length ) - 1 ) (pivot + 1 ) best best_root ) ”
  &&  emp
).

Definition P1040_entail_wit_11_3_split_goal_1 :=
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((left_score * right_score )) (32)) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= best)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left <= pivot)) (PreH17 : (pivot < right)) (PreH18 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH19 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  (RootPrefix ws ss left ((left + length ) - 1 ) (pivot + 1 ) best best_root )
.

Definition P1040_entail_wit_11_4 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= best)) (PreH2 : (pivot >= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (IntArray.full weight 30 ws )
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (left <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= (right + 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right (pivot + 1 ) best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= best)) (PreH2 : (pivot >= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  TT && emp 
|--
  “ (RootPrefix ws ss left ((left + length ) - 1 ) (pivot + 1 ) best best_root ) ”
  &&  emp
).

Definition P1040_entail_wit_11_4_split_goal_1 :=
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : ((unsigned_last_nbits (((left_score * right_score ) + (unsigned_last_nbits ((Znth pivot ws 0)) (32)) )) (32)) <= best)) (PreH2 : (pivot >= right)) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (2 <= length)) (PreH8 : (length <= n)) (PreH9 : (1 <= left)) (PreH10 : (left < right)) (PreH11 : (right <= n)) (PreH12 : (right = ((left + length ) - 1 ))) (PreH13 : (0 <= best)) (PreH14 : (best <= 4000000000)) (PreH15 : (RootPrefix ws ss left right pivot best best_root )) (PreH16 : (BuiltIntervals ws ss rs n length left )) (PreH17 : (left < pivot)) (PreH18 : (pivot <= right)) (PreH19 : (right_score = 1)) (PreH20 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (RootPrefix ws ss left ((left + length ) - 1 ) (pivot + 1 ) best best_root )
.

Definition P1040_entail_wit_12 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (pivot: Z) (best: Z) (best_root: Z)  (PreH1 : (pivot > right)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (left <= pivot)) (PreH13 : (pivot <= (right + 1 ))) (PreH14 : (0 <= best)) (PreH15 : (best <= 4000000000)) (PreH16 : (RootPrefix ws ss left right pivot best best_root )) (PreH17 : (BuiltIntervals ws ss rs n length left )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right (right + 1 ) best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  (UIntArray2.missing_i score left 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) (left) (ss_2) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) (left) (right)))
  **  (IntArray2.missing_i root left 0 30 30 rs_2 )
  **  (IntArray.missing_i (root + (left * (30 * sizeof(INT)))) right 0 30 ((@Znth (@list Z)) (left) (rs_2) ((@nil Z))) )
  **  ((((root + (left * (30 * sizeof(INT)))) + (right * sizeof(INT)))) # Int  |-> (MatrixGet (rs_2) (left) (right)))
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (score: Z) (root: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (pivot: Z) (best: Z) (best_root: Z)  (PreH1 : (pivot > right)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (left <= pivot)) (PreH13 : (pivot <= (right + 1 ))) (PreH14 : (0 <= best)) (PreH15 : (best <= 4000000000)) (PreH16 : (RootPrefix ws ss left right pivot best best_root )) (PreH17 : (BuiltIntervals ws ss rs n length left )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss_2 left right (right + 1 ) best best_root ) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length left ) ”
  &&  (UIntArray2.missing_i score left 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) (left) (ss_2) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) (left) (right)))
  **  (IntArray2.missing_i root left 0 30 30 rs_2 )
  **  (IntArray.missing_i (root + (left * (30 * sizeof(INT)))) right 0 30 ((@Znth (@list Z)) (left) (rs_2) ((@nil Z))) )
  **  ((((root + (left * (30 * sizeof(INT)))) + (right * sizeof(INT)))) # Int  |-> (MatrixGet (rs_2) (left) (right)))
).

Definition P1040_entail_wit_13 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= n)) (PreH10 : (right = ((left + length ) - 1 ))) (PreH11 : (0 <= best)) (PreH12 : (best <= 4000000000)) (PreH13 : (RootPrefix ws ss left right (right + 1 ) best best_root )) (PreH14 : (BuiltIntervals ws ss rs n length left )),
  (UIntArray2.missing_i score left 0 30 30 ss )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) (left) (ss) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> best)
  **  (IntArray2.missing_i root left 0 30 30 rs )
  **  (IntArray.missing_i (root + (left * (30 * sizeof(INT)))) right 0 30 ((@Znth (@list Z)) (left) (rs) ((@nil Z))) )
  **  ((((root + (left * (30 * sizeof(INT)))) + (right * sizeof(INT)))) # Int  |-> best_root)
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= (left + 1 )) ”
  &&  “ ((left + 1 ) <= ((n - length ) + 2 )) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length (left + 1 ) ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (score: Z) (root: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z)  (PreH1 : (best <= UINT_MAX)) (PreH2 : (best >= 0)) (PreH3 : (best_root <= INT_MAX)) (PreH4 : (best_root >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n < 30)) (PreH7 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH8 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH9 : (2 <= length)) (PreH10 : (length <= n)) (PreH11 : (1 <= left)) (PreH12 : (left < right)) (PreH13 : (right <= n)) (PreH14 : (right = ((left + length ) - 1 ))) (PreH15 : (0 <= best)) (PreH16 : (best <= 4000000000)) (PreH17 : (RootPrefix ws ss left right (right + 1 ) best best_root )) (PreH18 : (BuiltIntervals ws ss rs n length left )),
  (UIntArray2.missing_i score left 0 30 30 ss )
  **  (UIntArray.missing_i (score + (left * (30 * sizeof(UINT)))) right 0 30 ((@Znth (@list Z)) (left) (ss) ((@nil Z))) )
  **  ((((score + (left * (30 * sizeof(UINT)))) + (right * sizeof(UINT)))) # UInt  |-> best)
  **  (IntArray2.missing_i root left 0 30 30 rs )
  **  (IntArray.missing_i (root + (left * (30 * sizeof(INT)))) right 0 30 ((@Znth (@list Z)) (left) (rs) ((@nil Z))) )
  **  ((((root + (left * (30 * sizeof(INT)))) + (right * sizeof(INT)))) # Int  |-> best_root)
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= (left + 1 )) ”
  &&  “ ((left + 1 ) <= ((n - length ) + 2 )) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n length (left + 1 ) ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
).

Definition P1040_entail_wit_14 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= (length + 1 )) ”
  &&  “ ((length + 1 ) <= (n + 1 )) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n (length + 1 ) 1 ) ”
  &&  (UIntArray2.full score 30 30 ss_2 )
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  TT && emp 
|--
  “ (BuiltIntervals ws ss rs n (length + 1 ) 1 ) ”
  &&  emp
).

Definition P1040_entail_wit_14_split_goal_1 :=
forall (ws: (@list Z)) (n: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z)  (PreH1 : (((left + length ) - 1 ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left <= ((n - length ) + 2 ))) (PreH10 : (BuiltIntervals ws ss rs n length left )),
  (BuiltIntervals ws ss rs n (length + 1 ) 1 )
.

Definition P1040_entail_wit_15 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z)  (PreH1 : (length > n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= (n + 1 ))) (PreH8 : (BuiltIntervals ws ss rs n length 1 )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n (n + 1 ) 1 ) ”
  &&  (UIntArray2.missing_i score 1 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + (1 * (30 * sizeof(UINT)))) n 0 30 ((@Znth (@list Z)) (1) (ss_2) ((@nil Z))) )
  **  ((((score + (1 * (30 * sizeof(UINT)))) + (n * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) (1) (n)))
  **  (IntArray2.full root 30 30 rs_2 )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
) \/
(
forall (ws: (@list Z)) (n: Z) (score: Z) (root: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z)  (PreH1 : (length > n)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= (n + 1 ))) (PreH8 : (BuiltIntervals ws ss rs n length 1 )),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
|--
  EX (ss_2: (@list (@list Z)))  (rs_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (BuiltIntervals ws ss_2 rs_2 n (n + 1 ) 1 ) ”
  &&  (UIntArray2.missing_i score 1 0 30 30 ss_2 )
  **  (UIntArray.missing_i (score + (1 * (30 * sizeof(UINT)))) n 0 30 ((@Znth (@list Z)) (1) (ss_2) ((@nil Z))) )
  **  ((((score + (1 * (30 * sizeof(UINT)))) + (n * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss_2) (1) (n)))
  **  (IntArray2.full root 30 30 rs_2 )
).

Definition P1040_return_wit_1 :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (retval: Z) (out: (@list Z))  (PreH1 : (retval = (((1 + n ) - 1 ) + 1 ))) (PreH2 : (WrittenPreorder rs os out 1 n 1 )) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (BuiltIntervals ws ss rs n (n + 1 ) 1 )),
  (UIntArray.full (score + (1 * (30 * sizeof(UINT)))) 30 ((@replace_Znth Z) (n) ((MatrixGet (ss) (1) (n))) (((@Znth (@list Z)) (1) (ss) ((@nil Z))))) )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
  **  (UIntArray2.missing_i score 1 0 30 30 ss )
  **  (IntArray.full weight 30 ws )
|--
  EX (scores: (@list (@list Z)))  (roots: (@list (@list Z)))  (out_2: (@list Z)) ,
  “ (MaximumBinaryTreeScore ws n (Znth n ((@replace_Znth Z) (n) ((MatrixGet (ss) (1) (n))) (((@Znth (@list Z)) (1) (ss) ((@nil Z))))) 0) ((@sublist Z) (1) ((n + 1 )) (out_2)) ) ”
  &&  (UIntArray2.full score 30 30 scores )
  **  (IntArray2.full root 30 30 roots )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 out_2 )
) \/
(
forall (ws: (@list Z)) (os: (@list Z)) (n: Z) (score: Z) (root: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (retval: Z) (out: (@list Z))  (PreH1 : (retval = (((1 + n ) - 1 ) + 1 ))) (PreH2 : (WrittenPreorder rs os out 1 n 1 )) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (BuiltIntervals ws ss rs n (n + 1 ) 1 )),
  (UIntArray.full (score + (1 * (30 * sizeof(UINT)))) 30 ((@replace_Znth Z) (n) ((MatrixGet (ss) (1) (n))) (((@Znth (@list Z)) (1) (ss) ((@nil Z))))) )
  **  (IntArray2.full root 30 30 rs )
  **  (UIntArray2.missing_i score 1 0 30 30 ss )
|--
  EX (scores: (@list (@list Z)))  (roots: (@list (@list Z))) ,
  “ (MaximumBinaryTreeScore ws n (Znth n ((@replace_Znth Z) (n) ((MatrixGet (ss) (1) (n))) (((@Znth (@list Z)) (1) (ss) ((@nil Z))))) 0) ((@sublist Z) (1) ((n + 1 )) (out)) ) ”
  &&  (UIntArray2.full score 30 30 scores )
  **  (IntArray2.full root 30 30 roots )
).

Definition P1040_partial_solve_wit_1 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (BuiltIntervals ws ss rs n 1 i )),
  (UIntArray2.missing_i score i 0 30 30 ss )
  **  (UIntArray.missing_i (score + (i * (30 * sizeof(UINT)))) i 0 30 ((@Znth (@list Z)) (i) (ss) ((@nil Z))) )
  **  ((((score + (i * (30 * sizeof(UINT)))) + (i * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (i) (i)))
  **  (IntArray2.missing_i root i 0 30 30 rs )
  **  (IntArray.missing_i (root + (i * (30 * sizeof(INT)))) i 0 30 ((@Znth (@list Z)) (i) (rs) ((@nil Z))) )
  **  ((((root + (i * (30 * sizeof(INT)))) + (i * sizeof(INT)))) # Int  |-> (MatrixGet (rs) (i) (i)))
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BuiltIntervals ws ss rs n 1 i ) ”
  &&  (((weight + (i * sizeof(INT)))) # Int  |-> (Znth i ws 0))
  **  (IntArray.missing_i weight i 0 30 ws )
  **  (UIntArray2.missing_i score i 0 30 30 ss )
  **  (UIntArray.missing_i (score + (i * (30 * sizeof(UINT)))) i 0 30 ((@Znth (@list Z)) (i) (ss) ((@nil Z))) )
  **  ((((score + (i * (30 * sizeof(UINT)))) + (i * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (i) (i)))
  **  (IntArray2.missing_i root i 0 30 30 rs )
  **  (IntArray.missing_i (root + (i * (30 * sizeof(INT)))) i 0 30 ((@Znth (@list Z)) (i) (rs) ((@nil Z))) )
  **  ((((root + (i * (30 * sizeof(INT)))) + (i * sizeof(INT)))) # Int  |-> (MatrixGet (rs) (i) (i)))
  **  (IntArray.full order 30 os )
.

Definition P1040_partial_solve_wit_2 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (BuiltIntervals ws ss rs n 1 i )),
  (UIntArray.full (score + (i * (30 * sizeof(UINT)))) 30 ((@replace_Znth Z) (i) ((MatrixGet (ss) (i) (i))) (((@Znth (@list Z)) (i) (ss) ((@nil Z))))) )
  **  (IntArray.full (root + (i * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (i) ((MatrixGet (rs) (i) (i))) (((@Znth (@list Z)) (i) (rs) ((@nil Z))))) )
  **  (IntArray.full weight 30 ws )
  **  (UIntArray2.missing_i score i 0 30 30 ss )
  **  (IntArray2.missing_i root i 0 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BuiltIntervals ws ss rs n 1 i ) ”
  &&  ((((score + (i * (30 * sizeof(UINT)))) + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.missing_i (score + (i * (30 * sizeof(UINT)))) i 0 30 ((@replace_Znth Z) (i) ((MatrixGet (ss) (i) (i))) (((@Znth (@list Z)) (i) (ss) ((@nil Z))))) )
  **  (IntArray.full (root + (i * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (i) ((MatrixGet (rs) (i) (i))) (((@Znth (@list Z)) (i) (rs) ((@nil Z))))) )
  **  (IntArray.full weight 30 ws )
  **  (UIntArray2.missing_i score i 0 30 30 ss )
  **  (IntArray2.missing_i root i 0 30 30 rs )
  **  (IntArray.full order 30 os )
.

Definition P1040_partial_solve_wit_3 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (BuiltIntervals ws ss rs n 1 i )),
  (UIntArray.full (score + (i * (30 * sizeof(UINT)))) 30 ((@replace_Znth Z) (i) ((unsigned_last_nbits ((Znth i ws 0)) (32))) (((@replace_Znth Z) (i) ((MatrixGet (ss) (i) (i))) (((@Znth (@list Z)) (i) (ss) ((@nil Z))))))) )
  **  (IntArray.full (root + (i * (30 * sizeof(INT)))) 30 ((@replace_Znth Z) (i) ((MatrixGet (rs) (i) (i))) (((@Znth (@list Z)) (i) (rs) ((@nil Z))))) )
  **  (IntArray.full weight 30 ws )
  **  (UIntArray2.missing_i score i 0 30 30 ss )
  **  (IntArray2.missing_i root i 0 30 30 rs )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (BuiltIntervals ws ss rs n 1 i ) ”
  &&  ((((root + (i * (30 * sizeof(INT)))) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (root + (i * (30 * sizeof(INT)))) i 0 30 ((@replace_Znth Z) (i) ((MatrixGet (rs) (i) (i))) (((@Znth (@list Z)) (i) (rs) ((@nil Z))))) )
  **  (UIntArray.full (score + (i * (30 * sizeof(UINT)))) 30 ((@replace_Znth Z) (i) ((unsigned_last_nbits ((Znth i ws 0)) (32))) (((@replace_Znth Z) (i) ((MatrixGet (ss) (i) (i))) (((@Znth (@list Z)) (i) (ss) ((@nil Z))))))) )
  **  (IntArray.full weight 30 ws )
  **  (UIntArray2.missing_i score i 0 30 30 ss )
  **  (IntArray2.missing_i root i 0 30 30 rs )
  **  (IntArray.full order 30 os )
.

Definition P1040_partial_solve_wit_4 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (left_score: Z) (right_score: Z)  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (2 <= length)) (PreH6 : (length <= n)) (PreH7 : (1 <= left)) (PreH8 : (left < right)) (PreH9 : (right <= n)) (PreH10 : (right = ((left + length ) - 1 ))) (PreH11 : (0 <= best)) (PreH12 : (best <= 4000000000)) (PreH13 : (RootPrefix ws ss left right pivot best best_root )) (PreH14 : (BuiltIntervals ws ss rs n length left )) (PreH15 : (left <= pivot)) (PreH16 : (pivot < right)) (PreH17 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))) (PreH18 : (right_score = (ChildScore (ss) ((pivot + 1 )) (right)))),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss rs n length left ) ”
  &&  “ (left <= pivot) ”
  &&  “ (pivot < right) ”
  &&  “ (left_score = (ChildScore (ss) (left) ((pivot - 1 )))) ”
  &&  “ (right_score = (ChildScore (ss) ((pivot + 1 )) (right))) ”
  &&  (((weight + (pivot * sizeof(INT)))) # Int  |-> (Znth pivot ws 0))
  **  (IntArray.missing_i weight pivot 0 30 ws )
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
.

Definition P1040_partial_solve_wit_5 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (length: Z) (left: Z) (right: Z) (best: Z) (best_root: Z) (pivot: Z) (right_score: Z) (left_score: Z)  (PreH1 : (pivot >= right)) (PreH2 : (1 <= n)) (PreH3 : (n < 30)) (PreH4 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH5 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH6 : (2 <= length)) (PreH7 : (length <= n)) (PreH8 : (1 <= left)) (PreH9 : (left < right)) (PreH10 : (right <= n)) (PreH11 : (right = ((left + length ) - 1 ))) (PreH12 : (0 <= best)) (PreH13 : (best <= 4000000000)) (PreH14 : (RootPrefix ws ss left right pivot best best_root )) (PreH15 : (BuiltIntervals ws ss rs n length left )) (PreH16 : (left < pivot)) (PreH17 : (pivot <= right)) (PreH18 : (right_score = 1)) (PreH19 : (left_score = (ChildScore (ss) (left) ((pivot - 1 ))))),
  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (pivot >= right) ”
  &&  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (2 <= length) ”
  &&  “ (length <= n) ”
  &&  “ (1 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= n) ”
  &&  “ (right = ((left + length ) - 1 )) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 4000000000) ”
  &&  “ (RootPrefix ws ss left right pivot best best_root ) ”
  &&  “ (BuiltIntervals ws ss rs n length left ) ”
  &&  “ (left < pivot) ”
  &&  “ (pivot <= right) ”
  &&  “ (right_score = 1) ”
  &&  “ (left_score = (ChildScore (ss) (left) ((pivot - 1 )))) ”
  &&  (((weight + (pivot * sizeof(INT)))) # Int  |-> (Znth pivot ws 0))
  **  (IntArray.missing_i weight pivot 0 30 ws )
  **  (UIntArray2.full score 30 30 ss )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
.

Definition P1040_partial_solve_wit_6_pure :=
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z)))  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (BuiltIntervals ws ss rs n (n + 1 ) 1 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  (UIntArray2.missing_i score 1 0 30 30 ss )
  **  (UIntArray.missing_i (score + (1 * (30 * sizeof(UINT)))) n 0 30 ((@Znth (@list Z)) (1) (ss) ((@nil Z))) )
  **  ((((score + (1 * (30 * sizeof(UINT)))) + (n * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (1) (n)))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (RootsInRange rs 1 n ) ”
) \/
(
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z)))  (PreH1 : ((MatrixGet (ss) (1) (n)) <= UINT_MAX)) (PreH2 : ((MatrixGet (ss) (1) (n)) >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n < 30)) (PreH7 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH8 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH9 : (BuiltIntervals ws ss rs n (n + 1 ) 1 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  (UIntArray2.missing_i score 1 0 30 30 ss )
  **  (UIntArray.missing_i (score + (1 * (30 * sizeof(UINT)))) n 0 30 ((@Znth (@list Z)) (1) (ss) ((@nil Z))) )
  **  ((((score + (1 * (30 * sizeof(UINT)))) + (n * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (1) (n)))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (RootsInRange rs 1 n ) ”
).

Definition P1040_partial_solve_wit_6_pure_split_goal_1 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z)))  (PreH1 : ((MatrixGet (ss) (1) (n)) <= UINT_MAX)) (PreH2 : ((MatrixGet (ss) (1) (n)) >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n < 30)) (PreH7 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH8 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH9 : (BuiltIntervals ws ss rs n (n + 1 ) 1 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "root" ) )) # Ptr  |-> root)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  (UIntArray2.missing_i score 1 0 30 30 ss )
  **  (UIntArray.missing_i (score + (1 * (30 * sizeof(UINT)))) n 0 30 ((@Znth (@list Z)) (1) (ss) ((@nil Z))) )
  **  ((((score + (1 * (30 * sizeof(UINT)))) + (n * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (1) (n)))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (RootsInRange rs 1 n ) ”
.

Definition P1040_partial_solve_wit_6_aux :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z)))  (PreH1 : (1 <= n)) (PreH2 : (n < 30)) (PreH3 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH4 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH5 : (BuiltIntervals ws ss rs n (n + 1 ) 1 )),
  (UIntArray2.missing_i score 1 0 30 30 ss )
  **  (UIntArray.missing_i (score + (1 * (30 * sizeof(UINT)))) n 0 30 ((@Znth (@list Z)) (1) (ss) ((@nil Z))) )
  **  ((((score + (1 * (30 * sizeof(UINT)))) + (n * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (1) (n)))
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full weight 30 ws )
  **  (IntArray.full order 30 os )
|--
  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n < 30) ”
  &&  “ (1 <= 1) ”
  &&  “ ((((1 + n ) - 1 ) + 1 ) <= 30) ”
  &&  “ (RootsInRange rs 1 n ) ”
  &&  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (BuiltIntervals ws ss rs n (n + 1 ) 1 ) ”
  &&  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 os )
  **  (UIntArray2.missing_i score 1 0 30 30 ss )
  **  (UIntArray.missing_i (score + (1 * (30 * sizeof(UINT)))) n 0 30 ((@Znth (@list Z)) (1) (ss) ((@nil Z))) )
  **  ((((score + (1 * (30 * sizeof(UINT)))) + (n * sizeof(UINT)))) # UInt  |-> (MatrixGet (ss) (1) (n)))
  **  (IntArray.full weight 30 ws )
.

Definition P1040_partial_solve_wit_6 := P1040_partial_solve_wit_6_pure -> P1040_partial_solve_wit_6_aux.

Definition P1040_partial_solve_wit_7 :=
forall (ws: (@list Z)) (os: (@list Z)) (weight: Z) (n: Z) (score: Z) (root: Z) (order: Z) (ss: (@list (@list Z))) (rs: (@list (@list Z))) (retval: Z) (out: (@list Z))  (PreH1 : (retval = (((1 + n ) - 1 ) + 1 ))) (PreH2 : (WrittenPreorder rs os out 1 n 1 )) (PreH3 : (1 <= n)) (PreH4 : (n < 30)) (PreH5 : forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99)))) (PreH6 : forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000))) (PreH7 : (BuiltIntervals ws ss rs n (n + 1 ) 1 )),
  (UIntArray.full (score + (1 * (30 * sizeof(UINT)))) 30 ((@replace_Znth Z) (n) ((MatrixGet (ss) (1) (n))) (((@Znth (@list Z)) (1) (ss) ((@nil Z))))) )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
  **  (UIntArray2.missing_i score 1 0 30 30 ss )
  **  (IntArray.full weight 30 ws )
|--
  “ (retval = (((1 + n ) - 1 ) + 1 )) ”
  &&  “ (WrittenPreorder rs os out 1 n 1 ) ”
  &&  “ (1 <= n) ”
  &&  “ (n < 30) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (ws) (0))) /\ (((@Znth Z) (k) (ws) (0)) <= 99))) ”
  &&  “ forall (t : ScoreTree), ((IntervalTree 1 n t ) -> ((TreeScore (ws) (t)) <= 4000000000)) ”
  &&  “ (BuiltIntervals ws ss rs n (n + 1 ) 1 ) ”
  &&  ((((score + (1 * (30 * sizeof(UINT)))) + (n * sizeof(UINT)))) # UInt  |-> (Znth n ((@replace_Znth Z) (n) ((MatrixGet (ss) (1) (n))) (((@Znth (@list Z)) (1) (ss) ((@nil Z))))) 0))
  **  (UIntArray.missing_i (score + (1 * (30 * sizeof(UINT)))) n 0 30 ((@replace_Znth Z) (n) ((MatrixGet (ss) (1) (n))) (((@Znth (@list Z)) (1) (ss) ((@nil Z))))) )
  **  (IntArray2.full root 30 30 rs )
  **  (IntArray.full order 30 out )
  **  (UIntArray2.missing_i score 1 0 30 30 ss )
  **  (IntArray.full weight 30 ws )
.

Module Type VC_Correct.


Axiom proof_of_p1040_preorder_safety_wit_1 : p1040_preorder_safety_wit_1.
Axiom proof_of_p1040_preorder_safety_wit_2 : p1040_preorder_safety_wit_2.
Axiom proof_of_p1040_preorder_safety_wit_3 : p1040_preorder_safety_wit_3.
Axiom proof_of_p1040_preorder_safety_wit_4 : p1040_preorder_safety_wit_4.
Axiom proof_of_p1040_preorder_safety_wit_5 : p1040_preorder_safety_wit_5.
Axiom proof_of_p1040_preorder_safety_wit_6 : p1040_preorder_safety_wit_6.
Axiom proof_of_p1040_preorder_entail_wit_1 : p1040_preorder_entail_wit_1.
Axiom proof_of_p1040_preorder_entail_wit_2 : p1040_preorder_entail_wit_2.
Axiom proof_of_p1040_preorder_return_wit_1 : p1040_preorder_return_wit_1.
Axiom proof_of_p1040_preorder_return_wit_2 : p1040_preorder_return_wit_2.
Axiom proof_of_p1040_preorder_partial_solve_wit_1 : p1040_preorder_partial_solve_wit_1.
Axiom proof_of_p1040_preorder_partial_solve_wit_2_pure : p1040_preorder_partial_solve_wit_2_pure.
Axiom proof_of_p1040_preorder_partial_solve_wit_2 : p1040_preorder_partial_solve_wit_2.
Axiom proof_of_p1040_preorder_partial_solve_wit_3_pure : p1040_preorder_partial_solve_wit_3_pure.
Axiom proof_of_p1040_preorder_partial_solve_wit_3 : p1040_preorder_partial_solve_wit_3.
Axiom proof_of_P1040_safety_wit_1 : P1040_safety_wit_1.
Axiom proof_of_P1040_safety_wit_2 : P1040_safety_wit_2.
Axiom proof_of_P1040_safety_wit_3 : P1040_safety_wit_3.
Axiom proof_of_P1040_safety_wit_4 : P1040_safety_wit_4.
Axiom proof_of_P1040_safety_wit_5 : P1040_safety_wit_5.
Axiom proof_of_P1040_safety_wit_6 : P1040_safety_wit_6.
Axiom proof_of_P1040_safety_wit_7 : P1040_safety_wit_7.
Axiom proof_of_P1040_safety_wit_8 : P1040_safety_wit_8.
Axiom proof_of_P1040_safety_wit_9 : P1040_safety_wit_9.
Axiom proof_of_P1040_safety_wit_10 : P1040_safety_wit_10.
Axiom proof_of_P1040_safety_wit_11 : P1040_safety_wit_11.
Axiom proof_of_P1040_safety_wit_12 : P1040_safety_wit_12.
Axiom proof_of_P1040_safety_wit_13 : P1040_safety_wit_13.
Axiom proof_of_P1040_safety_wit_14 : P1040_safety_wit_14.
Axiom proof_of_P1040_safety_wit_15 : P1040_safety_wit_15.
Axiom proof_of_P1040_safety_wit_16 : P1040_safety_wit_16.
Axiom proof_of_P1040_safety_wit_17 : P1040_safety_wit_17.
Axiom proof_of_P1040_safety_wit_18 : P1040_safety_wit_18.
Axiom proof_of_P1040_safety_wit_19 : P1040_safety_wit_19.
Axiom proof_of_P1040_safety_wit_20 : P1040_safety_wit_20.
Axiom proof_of_P1040_safety_wit_21 : P1040_safety_wit_21.
Axiom proof_of_P1040_safety_wit_22 : P1040_safety_wit_22.
Axiom proof_of_P1040_safety_wit_23 : P1040_safety_wit_23.
Axiom proof_of_P1040_safety_wit_24 : P1040_safety_wit_24.
Axiom proof_of_P1040_safety_wit_25 : P1040_safety_wit_25.
Axiom proof_of_P1040_safety_wit_26 : P1040_safety_wit_26.
Axiom proof_of_P1040_safety_wit_27 : P1040_safety_wit_27.
Axiom proof_of_P1040_safety_wit_28 : P1040_safety_wit_28.
Axiom proof_of_P1040_safety_wit_29 : P1040_safety_wit_29.
Axiom proof_of_P1040_safety_wit_30 : P1040_safety_wit_30.
Axiom proof_of_P1040_safety_wit_31 : P1040_safety_wit_31.
Axiom proof_of_P1040_safety_wit_32 : P1040_safety_wit_32.
Axiom proof_of_P1040_safety_wit_33 : P1040_safety_wit_33.
Axiom proof_of_P1040_safety_wit_34 : P1040_safety_wit_34.
Axiom proof_of_P1040_entail_wit_1 : P1040_entail_wit_1.
Axiom proof_of_P1040_entail_wit_2 : P1040_entail_wit_2.
Axiom proof_of_P1040_entail_wit_3 : P1040_entail_wit_3.
Axiom proof_of_P1040_entail_wit_4 : P1040_entail_wit_4.
Axiom proof_of_P1040_entail_wit_5 : P1040_entail_wit_5.
Axiom proof_of_P1040_entail_wit_6 : P1040_entail_wit_6.
Axiom proof_of_P1040_entail_wit_7 : P1040_entail_wit_7.
Axiom proof_of_P1040_entail_wit_8 : P1040_entail_wit_8.
Axiom proof_of_P1040_entail_wit_9_1 : P1040_entail_wit_9_1.
Axiom proof_of_P1040_entail_wit_9_2 : P1040_entail_wit_9_2.
Axiom proof_of_P1040_entail_wit_10 : P1040_entail_wit_10.
Axiom proof_of_P1040_entail_wit_11_1 : P1040_entail_wit_11_1.
Axiom proof_of_P1040_entail_wit_11_2 : P1040_entail_wit_11_2.
Axiom proof_of_P1040_entail_wit_11_3 : P1040_entail_wit_11_3.
Axiom proof_of_P1040_entail_wit_11_4 : P1040_entail_wit_11_4.
Axiom proof_of_P1040_entail_wit_12 : P1040_entail_wit_12.
Axiom proof_of_P1040_entail_wit_13 : P1040_entail_wit_13.
Axiom proof_of_P1040_entail_wit_14 : P1040_entail_wit_14.
Axiom proof_of_P1040_entail_wit_15 : P1040_entail_wit_15.
Axiom proof_of_P1040_return_wit_1 : P1040_return_wit_1.
Axiom proof_of_P1040_partial_solve_wit_1 : P1040_partial_solve_wit_1.
Axiom proof_of_P1040_partial_solve_wit_2 : P1040_partial_solve_wit_2.
Axiom proof_of_P1040_partial_solve_wit_3 : P1040_partial_solve_wit_3.
Axiom proof_of_P1040_partial_solve_wit_4 : P1040_partial_solve_wit_4.
Axiom proof_of_P1040_partial_solve_wit_5 : P1040_partial_solve_wit_5.
Axiom proof_of_P1040_partial_solve_wit_6_pure : P1040_partial_solve_wit_6_pure.
Axiom proof_of_P1040_partial_solve_wit_6 : P1040_partial_solve_wit_6.
Axiom proof_of_P1040_partial_solve_wit_7 : P1040_partial_solve_wit_7.

End VC_Correct.
