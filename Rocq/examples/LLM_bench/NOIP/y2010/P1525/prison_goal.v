From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1525 Require Import prison_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1525 Require Import prison_c_program_spec.
Import prison_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1525.prison_lib.
Local Open Scope sac_scope.

(*----- Function dsu_initialize -----*)

Definition dsu_initialize_safety_wit_1 :=
forall (oldp: (@list Z)) (olds: (@list Z)) (parent: Z) (size: Z) (length: Z)  (PreH1 : (1 <= length)) (PreH2 : (length <= 40000)),
  ((( &( "vertex" ) )) # Int  |->_)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full parent length oldp )
  **  (IntArray.full size length olds )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dsu_initialize_safety_wit_2 :=
forall (parent: Z) (size: Z) (length: Z) (pl: (@list Z)) (sl: (@list Z)) (vertex: Z)  (PreH1 : (vertex < length)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex <= length)) (PreH6 : forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1)))),
  (IntArray.full parent length ((@replace_Znth Z) (vertex) (vertex) (pl)) )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full size length sl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dsu_initialize_safety_wit_3 :=
forall (parent: Z) (size: Z) (length: Z) (pl: (@list Z)) (sl: (@list Z)) (vertex: Z)  (PreH1 : (vertex < length)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex <= length)) (PreH6 : forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1)))),
  (IntArray.full size length ((@replace_Znth Z) (vertex) (1) (sl)) )
  **  (IntArray.full parent length ((@replace_Znth Z) (vertex) (vertex) (pl)) )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
|--
  “ ((vertex + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex + 1 )) ”
.

Definition dsu_initialize_safety_wit_4 :=
forall (parent: Z) (size: Z) (length: Z) (pl: (@list Z)) (sl: (@list Z)) (vertex: Z)  (PreH1 : (vertex < length)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex <= length)) (PreH6 : forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1)))),
  (IntArray.full size length ((@replace_Znth Z) (vertex) (1) (sl)) )
  **  (IntArray.full parent length ((@replace_Znth Z) (vertex) (vertex) (pl)) )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dsu_initialize_entail_wit_1 :=
(
forall (oldp: (@list Z)) (olds: (@list Z)) (parent: Z) (size: Z) (length: Z)  (PreH1 : (1 <= length)) (PreH2 : (length <= 40000)),
  ((( &( "vertex" ) )) # Int  |-> 0)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  (IntArray.full parent length oldp )
  **  (IntArray.full size length olds )
|--
  EX (pl: (@list Z))  (sl: (@list Z))  (vertex: Z) ,
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= length) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1))) ”
  &&  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
) \/
(
forall (oldp: (@list Z)) (olds: (@list Z)) (length: Z)  (PreH1 : (((@Zlength Z) (olds)) = length)) (PreH2 : (((@Zlength Z) (oldp)) = length)) (PreH3 : (1 <= length)) (PreH4 : (length <= 40000)),
  TT && emp 
|--
  “ forall (x : Z), (((0 <= x) /\ (x < 0)) -> ((((@Znth Z) (x) (oldp) (0)) = x) /\ (((@Znth Z) (x) (olds) (0)) = 1))) ”
  &&  emp
).

Definition dsu_initialize_entail_wit_1_split_goal_1 :=
forall (oldp: (@list Z)) (olds: (@list Z)) (length: Z)  (PreH1 : (((@Zlength Z) (olds)) = length)) (PreH2 : (((@Zlength Z) (oldp)) = length)) (PreH3 : (1 <= length)) (PreH4 : (length <= 40000)),
  forall (x : Z), (((0 <= x) /\ (x < 0)) -> ((((@Znth Z) (x) (oldp) (0)) = x) /\ (((@Znth Z) (x) (olds) (0)) = 1)))
.

Definition dsu_initialize_entail_wit_2 :=
(
forall (parent: Z) (size: Z) (length: Z) (pl: (@list Z)) (sl: (@list Z)) (vertex: Z)  (PreH1 : (vertex < length)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex <= length)) (PreH6 : forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1)))),
  (IntArray.full size length ((@replace_Znth Z) (vertex) (1) (sl)) )
  **  (IntArray.full parent length ((@replace_Znth Z) (vertex) (vertex) (pl)) )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "vertex" ) )) # Int  |-> (vertex + 1 ))
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z))  (vertex_2: Z) ,
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 <= length) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < vertex_2)) -> ((((@Znth Z) (x) (pl_2) (0)) = x) /\ (((@Znth Z) (x) (sl_2) (0)) = 1))) ”
  &&  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  (IntArray.full parent length pl_2 )
  **  (IntArray.full size length sl_2 )
) \/
(
forall (length: Z) (pl: (@list Z)) (sl: (@list Z)) (vertex: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (vertex) (vertex) (pl)))) = length)) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (vertex) (1) (sl)))) = length)) (PreH3 : (vertex < length)) (PreH4 : (1 <= length)) (PreH5 : (length <= 40000)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex <= length)) (PreH8 : forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1)))),
  TT && emp 
|--
  “ forall (x : Z), (((0 <= x) /\ (x < (vertex + 1 ))) -> ((((@Znth Z) (x) (((@replace_Znth Z) (vertex) (vertex) (pl))) (0)) = x) /\ (((@Znth Z) (x) (((@replace_Znth Z) (vertex) (1) (sl))) (0)) = 1))) ”
  &&  emp
).

Definition dsu_initialize_entail_wit_2_split_goal_1 :=
forall (length: Z) (pl: (@list Z)) (sl: (@list Z)) (vertex: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (vertex) (vertex) (pl)))) = length)) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (vertex) (1) (sl)))) = length)) (PreH3 : (vertex < length)) (PreH4 : (1 <= length)) (PreH5 : (length <= 40000)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex <= length)) (PreH8 : forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1)))),
  forall (x : Z), (((0 <= x) /\ (x < (vertex + 1 ))) -> ((((@Znth Z) (x) (((@replace_Znth Z) (vertex) (vertex) (pl))) (0)) = x) /\ (((@Znth Z) (x) (((@replace_Znth Z) (vertex) (1) (sl))) (0)) = 1)))
.

Definition dsu_initialize_return_wit_1 :=
(
forall (parent: Z) (size: Z) (length: Z) (pl: (@list Z)) (sl: (@list Z)) (vertex: Z)  (PreH1 : (vertex >= length)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex <= length)) (PreH6 : forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1)))),
  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z))  (rl: (@list Z)) ,
  “ (PrisonSized pl_2 sl_2 rl ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < length)) -> (((@Znth Z) (x) (rl) (0)) = x)) ”
  &&  (IntArray.full parent length pl_2 )
  **  (IntArray.full size length sl_2 )
) \/
(
forall (length: Z) (pl: (@list Z)) (sl: (@list Z)) (vertex: Z)  (PreH1 : (vertex >= length)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex <= length)) (PreH6 : forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1)))),
  TT && emp 
|--
  EX (rl: (@list Z)) ,
  “ (PrisonSized pl sl rl ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < length)) -> (((@Znth Z) (x) (rl) (0)) = x)) ”
  &&  emp
).

Definition dsu_initialize_partial_solve_wit_1 :=
forall (parent: Z) (size: Z) (length: Z) (pl: (@list Z)) (sl: (@list Z)) (vertex: Z)  (PreH1 : (vertex < length)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex <= length)) (PreH6 : forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1)))),
  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  “ (vertex < length) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= length) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1))) ”
  &&  (((parent + (vertex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i parent vertex 0 length pl )
  **  (IntArray.full size length sl )
.

Definition dsu_initialize_partial_solve_wit_2 :=
forall (parent: Z) (size: Z) (length: Z) (pl: (@list Z)) (sl: (@list Z)) (vertex: Z)  (PreH1 : (vertex < length)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex <= length)) (PreH6 : forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1)))),
  (IntArray.full parent length ((@replace_Znth Z) (vertex) (vertex) (pl)) )
  **  (IntArray.full size length sl )
|--
  “ (vertex < length) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= length) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < vertex)) -> ((((@Znth Z) (x) (pl) (0)) = x) /\ (((@Znth Z) (x) (sl) (0)) = 1))) ”
  &&  (((size + (vertex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i size vertex 0 length sl )
  **  (IntArray.full parent length ((@replace_Znth Z) (vertex) (vertex) (pl)) )
.

(*----- Function dsu_find -----*)

Definition dsu_find_entail_wit_1 :=
(
forall (pl: (@list Z)) (parent: Z) (length: Z) (vertex: Z) (rl: (@list Z))  (PreH1 : (1 <= length)) (PreH2 : (length <= 40000)) (PreH3 : (0 <= vertex)) (PreH4 : (vertex < length)) (PreH5 : (PrisonForest pl rl )),
  (IntArray.full parent length pl )
  **  ((( &( "next" ) )) # Int  |-> (Znth vertex pl 0))
  **  ((( &( "current" ) )) # Int  |-> vertex)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
|--
  EX (rl_2: (@list Z))  (current: Z)  (next: Z) ,
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < length) ”
  &&  “ (0 <= current) ”
  &&  “ (current < length) ”
  &&  “ (0 <= next) ”
  &&  “ (next < length) ”
  &&  “ (next = ((@Znth Z) (current) (pl) (0))) ”
  &&  “ (((@Znth Z) (current) (rl_2) (0)) = ((@Znth Z) (vertex) (rl_2) (0))) ”
  &&  “ (PrisonForest pl rl_2 ) ”
  &&  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "next" ) )) # Int  |-> next)
  **  (IntArray.full parent length pl )
) \/
(
forall (pl: (@list Z)) (length: Z) (vertex: Z) (rl: (@list Z))  (PreH1 : (((@Zlength Z) (pl)) = length)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < length)) (PreH6 : (PrisonForest pl rl )),
  TT && emp 
|--
  “ (((@Znth Z) (vertex) (pl) (0)) < length) ”
  &&  “ (0 <= ((@Znth Z) (vertex) (pl) (0))) ”
  &&  emp
).

Definition dsu_find_entail_wit_1_split_goal_1 :=
forall (pl: (@list Z)) (length: Z) (vertex: Z) (rl: (@list Z))  (PreH1 : (((@Zlength Z) (pl)) = length)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < length)) (PreH6 : (PrisonForest pl rl )),
  (((@Znth Z) (vertex) (pl) (0)) < length)
.

Definition dsu_find_entail_wit_1_split_goal_2 :=
forall (pl: (@list Z)) (length: Z) (vertex: Z) (rl: (@list Z))  (PreH1 : (((@Zlength Z) (pl)) = length)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < length)) (PreH6 : (PrisonForest pl rl )),
  (0 <= ((@Znth Z) (vertex) (pl) (0)))
.

Definition dsu_find_entail_wit_2 :=
(
forall (pl: (@list Z)) (parent: Z) (length: Z) (vertex: Z) (rl: (@list Z)) (current: Z) (next: Z)  (PreH1 : (next <> current)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < length)) (PreH6 : (0 <= current)) (PreH7 : (current < length)) (PreH8 : (0 <= next)) (PreH9 : (next < length)) (PreH10 : (next = ((@Znth Z) (current) (pl) (0)))) (PreH11 : (((@Znth Z) (current) (rl) (0)) = ((@Znth Z) (vertex) (rl) (0)))) (PreH12 : (PrisonForest pl rl )),
  (IntArray.full parent length pl )
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "current" ) )) # Int  |-> next)
  **  ((( &( "next" ) )) # Int  |-> (Znth next pl 0))
|--
  EX (rl_2: (@list Z))  (current_2: Z)  (next_2: Z) ,
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < length) ”
  &&  “ (0 <= current_2) ”
  &&  “ (current_2 < length) ”
  &&  “ (0 <= next_2) ”
  &&  “ (next_2 < length) ”
  &&  “ (next_2 = ((@Znth Z) (current_2) (pl) (0))) ”
  &&  “ (((@Znth Z) (current_2) (rl_2) (0)) = ((@Znth Z) (vertex) (rl_2) (0))) ”
  &&  “ (PrisonForest pl rl_2 ) ”
  &&  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "current" ) )) # Int  |-> current_2)
  **  ((( &( "next" ) )) # Int  |-> next_2)
  **  (IntArray.full parent length pl )
) \/
(
forall (pl: (@list Z)) (length: Z) (vertex: Z) (rl: (@list Z)) (current: Z) (next: Z)  (PreH1 : (((@Zlength Z) (pl)) = length)) (PreH2 : (next <> current)) (PreH3 : (1 <= length)) (PreH4 : (length <= 40000)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < length)) (PreH7 : (0 <= current)) (PreH8 : (current < length)) (PreH9 : (0 <= next)) (PreH10 : (next < length)) (PreH11 : (next = ((@Znth Z) (current) (pl) (0)))) (PreH12 : (((@Znth Z) (current) (rl) (0)) = ((@Znth Z) (vertex) (rl) (0)))) (PreH13 : (PrisonForest pl rl )),
  TT && emp 
|--
  EX (rl_2: (@list Z)) ,
  “ ((Znth ((@Znth Z) (current) (pl) (0)) pl 0) = ((@Znth Z) (((@Znth Z) (current) (pl) (0))) (pl) (0))) ”
  &&  “ ((Znth ((@Znth Z) (current) (pl) (0)) pl 0) = ((@Znth Z) (((@Znth Z) (current) (pl) (0))) (pl) (0))) ”
  &&  “ ((Znth ((@Znth Z) (current) (pl) (0)) pl 0) = ((@Znth Z) (((@Znth Z) (current) (pl) (0))) (pl) (0))) ”
  &&  “ (0 <= ((@Znth Z) (((@Znth Z) (current) (pl) (0))) (pl) (0))) ”
  &&  “ (((@Znth Z) (((@Znth Z) (current) (pl) (0))) (pl) (0)) < ((@Zlength Z) (pl))) ”
  &&  “ (((@Znth Z) (((@Znth Z) (current) (pl) (0))) (rl_2) (0)) = ((@Znth Z) (vertex) (rl_2) (0))) ”
  &&  “ (PrisonForest pl rl_2 ) ”
  &&  emp
).

Definition dsu_find_return_wit_1 :=
(
forall (pl: (@list Z)) (parent: Z) (length: Z) (vertex: Z) (rl: (@list Z)) (current: Z) (next: Z)  (PreH1 : (next = current)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < length)) (PreH6 : (0 <= current)) (PreH7 : (current < length)) (PreH8 : (0 <= next)) (PreH9 : (next < length)) (PreH10 : (next = ((@Znth Z) (current) (pl) (0)))) (PreH11 : (((@Znth Z) (current) (rl) (0)) = ((@Znth Z) (vertex) (rl) (0)))) (PreH12 : (PrisonForest pl rl )),
  (IntArray.full parent length pl )
|--
  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (current = ((@Znth Z) (vertex) (rl_2) (0)))) ”
  &&  “ (0 <= current) ”
  &&  “ (current < length) ”
  &&  “ (((@Znth Z) (current) (pl) (0)) = current) ”
  &&  (IntArray.full parent length pl )
) \/
(
forall (pl: (@list Z)) (length: Z) (vertex: Z) (rl: (@list Z)) (current: Z) (next: Z)  (PreH1 : (next = current)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < length)) (PreH6 : (0 <= current)) (PreH7 : (current < length)) (PreH8 : (0 <= next)) (PreH9 : (next < length)) (PreH10 : (next = ((@Znth Z) (current) (pl) (0)))) (PreH11 : (((@Znth Z) (current) (rl) (0)) = ((@Znth Z) (vertex) (rl) (0)))) (PreH12 : (PrisonForest pl rl )),
  TT && emp 
|--
  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (current = ((@Znth Z) (vertex) (rl_2) (0)))) ”
  &&  emp
).

Definition dsu_find_return_wit_1_split_goal_1 :=
forall (pl: (@list Z)) (length: Z) (vertex: Z) (rl: (@list Z)) (current: Z) (next: Z)  (PreH1 : (next = current)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < length)) (PreH6 : (0 <= current)) (PreH7 : (current < length)) (PreH8 : (0 <= next)) (PreH9 : (next < length)) (PreH10 : (next = ((@Znth Z) (current) (pl) (0)))) (PreH11 : (((@Znth Z) (current) (rl) (0)) = ((@Znth Z) (vertex) (rl) (0)))) (PreH12 : (PrisonForest pl rl )),
  forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (current = ((@Znth Z) (vertex) (rl_2) (0))))
.

Definition dsu_find_partial_solve_wit_1 :=
forall (pl: (@list Z)) (parent: Z) (length: Z) (vertex: Z) (rl: (@list Z))  (PreH1 : (1 <= length)) (PreH2 : (length <= 40000)) (PreH3 : (0 <= vertex)) (PreH4 : (vertex < length)) (PreH5 : (PrisonForest pl rl )),
  (IntArray.full parent length pl )
|--
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < length) ”
  &&  “ (PrisonForest pl rl ) ”
  &&  (((parent + (vertex * sizeof(INT)))) # Int  |-> (Znth vertex pl 0))
  **  (IntArray.missing_i parent vertex 0 length pl )
.

Definition dsu_find_partial_solve_wit_2 :=
forall (pl: (@list Z)) (parent: Z) (length: Z) (vertex: Z) (rl: (@list Z)) (current: Z) (next: Z)  (PreH1 : (next <> current)) (PreH2 : (1 <= length)) (PreH3 : (length <= 40000)) (PreH4 : (0 <= vertex)) (PreH5 : (vertex < length)) (PreH6 : (0 <= current)) (PreH7 : (current < length)) (PreH8 : (0 <= next)) (PreH9 : (next < length)) (PreH10 : (next = ((@Znth Z) (current) (pl) (0)))) (PreH11 : (((@Znth Z) (current) (rl) (0)) = ((@Znth Z) (vertex) (rl) (0)))) (PreH12 : (PrisonForest pl rl )),
  (IntArray.full parent length pl )
|--
  “ (next <> current) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < length) ”
  &&  “ (0 <= current) ”
  &&  “ (current < length) ”
  &&  “ (0 <= next) ”
  &&  “ (next < length) ”
  &&  “ (next = ((@Znth Z) (current) (pl) (0))) ”
  &&  “ (((@Znth Z) (current) (rl) (0)) = ((@Znth Z) (vertex) (rl) (0))) ”
  &&  “ (PrisonForest pl rl ) ”
  &&  (((parent + (next * sizeof(INT)))) # Int  |-> (Znth next pl 0))
  **  (IntArray.missing_i parent next 0 length pl )
.

(*----- Function dsu_unite -----*)

Definition dsu_unite_safety_wit_1 :=
(
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) < (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full parent length ((@replace_Znth Z) (retval) (retval_2) (pl)) )
  **  (IntArray.full size length sl )
  **  ((( &( "size_v" ) )) # Int  |-> (Znth retval_2 sl 0))
  **  ((( &( "size_u" ) )) # Int  |-> (Znth retval sl 0))
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ (((Znth retval sl 0) + (Znth retval_2 sl 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth retval sl 0) + (Znth retval_2 sl 0) )) ”
) \/
(
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) < (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full parent length ((@replace_Znth Z) (retval) (retval_2) (pl)) )
  **  (IntArray.full size length sl )
  **  ((( &( "size_v" ) )) # Int  |-> (Znth retval_2 sl 0))
  **  ((( &( "size_u" ) )) # Int  |-> (Znth retval sl 0))
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ (((Znth retval sl 0) + (Znth retval_2 sl 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth retval sl 0) + (Znth retval_2 sl 0) )) ”
).

Definition dsu_unite_safety_wit_1_split_goal_1 :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) < (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full parent length ((@replace_Znth Z) (retval) (retval_2) (pl)) )
  **  (IntArray.full size length sl )
  **  ((( &( "size_v" ) )) # Int  |-> (Znth retval_2 sl 0))
  **  ((( &( "size_u" ) )) # Int  |-> (Znth retval sl 0))
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ (((Znth retval sl 0) + (Znth retval_2 sl 0) ) <= INT_MAX) ”
.

Definition dsu_unite_safety_wit_1_split_goal_2 :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) < (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full parent length ((@replace_Znth Z) (retval) (retval_2) (pl)) )
  **  (IntArray.full size length sl )
  **  ((( &( "size_v" ) )) # Int  |-> (Znth retval_2 sl 0))
  **  ((( &( "size_u" ) )) # Int  |-> (Znth retval sl 0))
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ ((INT_MIN) <= ((Znth retval sl 0) + (Znth retval_2 sl 0) )) ”
.

Definition dsu_unite_safety_wit_2 :=
(
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) >= (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full parent length ((@replace_Znth Z) (retval_2) (retval) (pl)) )
  **  (IntArray.full size length sl )
  **  ((( &( "size_v" ) )) # Int  |-> (Znth retval_2 sl 0))
  **  ((( &( "size_u" ) )) # Int  |-> (Znth retval sl 0))
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ (((Znth retval sl 0) + (Znth retval_2 sl 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth retval sl 0) + (Znth retval_2 sl 0) )) ”
) \/
(
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) >= (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full parent length ((@replace_Znth Z) (retval_2) (retval) (pl)) )
  **  (IntArray.full size length sl )
  **  ((( &( "size_v" ) )) # Int  |-> (Znth retval_2 sl 0))
  **  ((( &( "size_u" ) )) # Int  |-> (Znth retval sl 0))
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ (((Znth retval sl 0) + (Znth retval_2 sl 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth retval sl 0) + (Znth retval_2 sl 0) )) ”
).

Definition dsu_unite_safety_wit_2_split_goal_1 :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) >= (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full parent length ((@replace_Znth Z) (retval_2) (retval) (pl)) )
  **  (IntArray.full size length sl )
  **  ((( &( "size_v" ) )) # Int  |-> (Znth retval_2 sl 0))
  **  ((( &( "size_u" ) )) # Int  |-> (Znth retval sl 0))
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ (((Znth retval sl 0) + (Znth retval_2 sl 0) ) <= INT_MAX) ”
.

Definition dsu_unite_safety_wit_2_split_goal_2 :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) >= (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full parent length ((@replace_Znth Z) (retval_2) (retval) (pl)) )
  **  (IntArray.full size length sl )
  **  ((( &( "size_v" ) )) # Int  |-> (Znth retval_2 sl 0))
  **  ((( &( "size_u" ) )) # Int  |-> (Znth retval sl 0))
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ ((INT_MIN) <= ((Znth retval sl 0) + (Znth retval_2 sl 0) )) ”
.

Definition dsu_unite_return_wit_1 :=
(
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) < (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full size length ((@replace_Znth Z) (retval_2) (((Znth retval sl 0) + (Znth retval_2 sl 0) )) (sl)) )
  **  (IntArray.full parent length ((@replace_Znth Z) (retval) (retval_2) (pl)) )
|--
  EX (pl1: (@list Z))  (sl1: (@list Z))  (rl1: (@list Z)) ,
  “ (PrisonSized pl1 sl1 rl1 ) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length u v )) ”
  &&  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
) \/
(
forall (pl: (@list Z)) (sl: (@list Z)) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) < (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  TT && emp 
|--
  EX (rl1: (@list Z)) ,
  “ (PrisonSized ((@replace_Znth Z) (((@Znth Z) (retval) (pl) (0))) (((@Znth Z) (retval_2) (pl) (0))) (pl)) ((@replace_Znth Z) (((@Znth Z) (retval_2) (pl) (0))) (((Znth ((@Znth Z) (retval) (pl) (0)) sl 0) + (Znth ((@Znth Z) (retval_2) (pl) (0)) sl 0) )) (sl)) rl1 ) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length u v )) ”
  &&  emp
).

Definition dsu_unite_return_wit_2 :=
(
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) >= (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full size length ((@replace_Znth Z) (retval) (((Znth retval sl 0) + (Znth retval_2 sl 0) )) (sl)) )
  **  (IntArray.full parent length ((@replace_Znth Z) (retval_2) (retval) (pl)) )
|--
  EX (pl1: (@list Z))  (sl1: (@list Z))  (rl1: (@list Z)) ,
  “ (PrisonSized pl1 sl1 rl1 ) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length u v )) ”
  &&  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
) \/
(
forall (pl: (@list Z)) (sl: (@list Z)) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) >= (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  TT && emp 
|--
  EX (rl1: (@list Z)) ,
  “ (PrisonSized ((@replace_Znth Z) (((@Znth Z) (retval_2) (pl) (0))) (((@Znth Z) (retval) (pl) (0))) (pl)) ((@replace_Znth Z) (((@Znth Z) (retval) (pl) (0))) (((Znth ((@Znth Z) (retval) (pl) (0)) sl 0) + (Znth ((@Znth Z) (retval_2) (pl) (0)) sl 0) )) (sl)) rl1 ) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length u v )) ”
  &&  emp
).

Definition dsu_unite_return_wit_3 :=
(
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : (1 <= length)) (PreH11 : (length <= 40000)) (PreH12 : (0 <= u)) (PreH13 : (u < length)) (PreH14 : (0 <= v)) (PreH15 : (v < length)) (PreH16 : (PrisonSized pl sl rl )),
  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (pl1: (@list Z))  (sl1: (@list Z))  (rl1: (@list Z)) ,
  “ (PrisonSized pl1 sl1 rl1 ) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length u v )) ”
  &&  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
) \/
(
forall (pl: (@list Z)) (sl: (@list Z)) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : (1 <= length)) (PreH11 : (length <= 40000)) (PreH12 : (0 <= u)) (PreH13 : (u < length)) (PreH14 : (0 <= v)) (PreH15 : (v < length)) (PreH16 : (PrisonSized pl sl rl )),
  TT && emp 
|--
  EX (rl1: (@list Z)) ,
  “ (PrisonSized pl sl rl1 ) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length u v )) ”
  &&  emp
).

Definition dsu_unite_partial_solve_wit_1_pure :=
(
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z))  (PreH1 : (1 <= length)) (PreH2 : (length <= 40000)) (PreH3 : (0 <= u)) (PreH4 : (u < length)) (PreH5 : (0 <= v)) (PreH6 : (v < length)) (PreH7 : (PrisonSized pl sl rl )),
  ((( &( "root_u" ) )) # Int  |->_)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (PrisonForest pl rl_2 ) ”
) \/
(
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z))  (PreH1 : (v <= INT_MAX)) (PreH2 : (u <= INT_MAX)) (PreH3 : (length <= INT_MAX)) (PreH4 : (v >= INT_MIN)) (PreH5 : (u >= INT_MIN)) (PreH6 : (length >= INT_MIN)) (PreH7 : (1 <= length)) (PreH8 : (length <= 40000)) (PreH9 : (0 <= u)) (PreH10 : (u < length)) (PreH11 : (0 <= v)) (PreH12 : (v < length)) (PreH13 : (PrisonSized pl sl rl )),
  ((( &( "root_u" ) )) # Int  |->_)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (PrisonForest pl rl_2 ) ”
).

Definition dsu_unite_partial_solve_wit_1_aux :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z))  (PreH1 : (1 <= length)) (PreH2 : (length <= 40000)) (PreH3 : (0 <= u)) (PreH4 : (u < length)) (PreH5 : (0 <= v)) (PreH6 : (v < length)) (PreH7 : (PrisonSized pl sl rl )),
  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= u) ”
  &&  “ (u < length) ”
  &&  “ (PrisonForest pl rl_2 ) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= u) ”
  &&  “ (u < length) ”
  &&  “ (0 <= v) ”
  &&  “ (v < length) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
.

Definition dsu_unite_partial_solve_wit_1 := dsu_unite_partial_solve_wit_1_pure -> dsu_unite_partial_solve_wit_1_aux.

Definition dsu_unite_partial_solve_wit_2_pure :=
(
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z)  (PreH1 : forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval = ((@Znth Z) (u) (rl_3) (0))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < length)) (PreH4 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH5 : (1 <= length)) (PreH6 : (length <= 40000)) (PreH7 : (0 <= u)) (PreH8 : (u < length)) (PreH9 : (0 <= v)) (PreH10 : (v < length)) (PreH11 : (PrisonSized pl sl rl )),
  ((( &( "root_v" ) )) # Int  |->_)
  **  (IntArray.full parent length pl )
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (PrisonForest pl rl_2 ) ”
) \/
(
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (u <= INT_MAX)) (PreH3 : (length <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (v >= INT_MIN)) (PreH6 : (u >= INT_MIN)) (PreH7 : (length >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval = ((@Znth Z) (u) (rl_3) (0))))) (PreH10 : (0 <= retval)) (PreH11 : (retval < length)) (PreH12 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH13 : (1 <= length)) (PreH14 : (length <= 40000)) (PreH15 : (0 <= u)) (PreH16 : (u < length)) (PreH17 : (0 <= v)) (PreH18 : (v < length)) (PreH19 : (PrisonSized pl sl rl )),
  ((( &( "root_v" ) )) # Int  |->_)
  **  (IntArray.full parent length pl )
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (PrisonForest pl rl_2 ) ”
).

Definition dsu_unite_partial_solve_wit_2_aux :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z)  (PreH1 : forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval = ((@Znth Z) (u) (rl_3) (0))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < length)) (PreH4 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH5 : (1 <= length)) (PreH6 : (length <= 40000)) (PreH7 : (0 <= u)) (PreH8 : (u < length)) (PreH9 : (0 <= v)) (PreH10 : (v < length)) (PreH11 : (PrisonSized pl sl rl )),
  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= v) ”
  &&  “ (v < length) ”
  &&  “ (PrisonForest pl rl_2 ) ”
  &&  “ forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval = ((@Znth Z) (u) (rl_3) (0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (((@Znth Z) (retval) (pl) (0)) = retval) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= u) ”
  &&  “ (u < length) ”
  &&  “ (0 <= v) ”
  &&  “ (v < length) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
.

Definition dsu_unite_partial_solve_wit_2 := dsu_unite_partial_solve_wit_2_pure -> dsu_unite_partial_solve_wit_2_aux.

Definition dsu_unite_partial_solve_wit_3 :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : (1 <= length)) (PreH11 : (length <= 40000)) (PreH12 : (0 <= u)) (PreH13 : (u < length)) (PreH14 : (0 <= v)) (PreH15 : (v < length)) (PreH16 : (PrisonSized pl sl rl )),
  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  “ (retval <> retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0)))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < length) ”
  &&  “ (((@Znth Z) (retval_2) (pl) (0)) = retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (((@Znth Z) (retval) (pl) (0)) = retval) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= u) ”
  &&  “ (u < length) ”
  &&  “ (0 <= v) ”
  &&  “ (v < length) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  (((size + (retval * sizeof(INT)))) # Int  |-> (Znth retval sl 0))
  **  (IntArray.missing_i size retval 0 length sl )
  **  (IntArray.full parent length pl )
.

Definition dsu_unite_partial_solve_wit_4 :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : (1 <= length)) (PreH11 : (length <= 40000)) (PreH12 : (0 <= u)) (PreH13 : (u < length)) (PreH14 : (0 <= v)) (PreH15 : (v < length)) (PreH16 : (PrisonSized pl sl rl )),
  (IntArray.full size length sl )
  **  (IntArray.full parent length pl )
|--
  “ (retval <> retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0)))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < length) ”
  &&  “ (((@Znth Z) (retval_2) (pl) (0)) = retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (((@Znth Z) (retval) (pl) (0)) = retval) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= u) ”
  &&  “ (u < length) ”
  &&  “ (0 <= v) ”
  &&  “ (v < length) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  (((size + (retval_2 * sizeof(INT)))) # Int  |-> (Znth retval_2 sl 0))
  **  (IntArray.missing_i size retval_2 0 length sl )
  **  (IntArray.full parent length pl )
.

Definition dsu_unite_partial_solve_wit_5 :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) < (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full size length sl )
  **  (IntArray.full parent length pl )
|--
  “ ((Znth retval sl 0) < (Znth retval_2 sl 0)) ”
  &&  “ (retval <> retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0)))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < length) ”
  &&  “ (((@Znth Z) (retval_2) (pl) (0)) = retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (((@Znth Z) (retval) (pl) (0)) = retval) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= u) ”
  &&  “ (u < length) ”
  &&  “ (0 <= v) ”
  &&  “ (v < length) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  (((parent + (retval * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i parent retval 0 length pl )
  **  (IntArray.full size length sl )
.

Definition dsu_unite_partial_solve_wit_6 :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) < (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full parent length ((@replace_Znth Z) (retval) (retval_2) (pl)) )
  **  (IntArray.full size length sl )
|--
  “ ((Znth retval sl 0) < (Znth retval_2 sl 0)) ”
  &&  “ (retval <> retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0)))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < length) ”
  &&  “ (((@Znth Z) (retval_2) (pl) (0)) = retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (((@Znth Z) (retval) (pl) (0)) = retval) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= u) ”
  &&  “ (u < length) ”
  &&  “ (0 <= v) ”
  &&  “ (v < length) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  (((size + (retval_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i size retval_2 0 length sl )
  **  (IntArray.full parent length ((@replace_Znth Z) (retval) (retval_2) (pl)) )
.

Definition dsu_unite_partial_solve_wit_7 :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) >= (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full size length sl )
  **  (IntArray.full parent length pl )
|--
  “ ((Znth retval sl 0) >= (Znth retval_2 sl 0)) ”
  &&  “ (retval <> retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0)))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < length) ”
  &&  “ (((@Znth Z) (retval_2) (pl) (0)) = retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (((@Znth Z) (retval) (pl) (0)) = retval) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= u) ”
  &&  “ (u < length) ”
  &&  “ (0 <= v) ”
  &&  “ (v < length) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  (((parent + (retval_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i parent retval_2 0 length pl )
  **  (IntArray.full size length sl )
.

Definition dsu_unite_partial_solve_wit_8 :=
forall (pl: (@list Z)) (sl: (@list Z)) (parent: Z) (size: Z) (length: Z) (u: Z) (v: Z) (rl: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth retval sl 0) >= (Znth retval_2 sl 0))) (PreH2 : (retval <> retval_2)) (PreH3 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 < length)) (PreH6 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH7 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval < length)) (PreH10 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH11 : (1 <= length)) (PreH12 : (length <= 40000)) (PreH13 : (0 <= u)) (PreH14 : (u < length)) (PreH15 : (0 <= v)) (PreH16 : (v < length)) (PreH17 : (PrisonSized pl sl rl )),
  (IntArray.full parent length ((@replace_Znth Z) (retval_2) (retval) (pl)) )
  **  (IntArray.full size length sl )
|--
  “ ((Znth retval sl 0) >= (Znth retval_2 sl 0)) ”
  &&  “ (retval <> retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) (v) (rl_2) (0)))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < length) ”
  &&  “ (((@Znth Z) (retval_2) (pl) (0)) = retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) (u) (rl_2) (0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (((@Znth Z) (retval) (pl) (0)) = retval) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= u) ”
  &&  “ (u < length) ”
  &&  “ (0 <= v) ”
  &&  “ (v < length) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  (((size + (retval * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i size retval 0 length sl )
  **  (IntArray.full parent length ((@replace_Znth Z) (retval_2) (retval) (pl)) )
.

(*----- Function prison_feasible -----*)

Definition prison_feasible_safety_wit_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (oldp: (@list Z)) (olds: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (0 <= threshold)) (PreH6 : (threshold <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) oldp )
  **  (IntArray.full size (2 * n ) olds )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition prison_feasible_safety_wit_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (oldp: (@list Z)) (olds: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (0 <= threshold)) (PreH6 : (threshold <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "length" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) oldp )
  **  (IntArray.full size (2 * n ) olds )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prison_feasible_safety_wit_3 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z))  (PreH1 : (PrisonSized pl sl rl )) (PreH2 : forall (x : Z), (((0 <= x) /\ (x < (2 * n ))) -> (((@Znth Z) (x) (rl) (0)) = x))) (PreH3 : (1 <= n)) (PreH4 : (n <= 20000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= threshold)) (PreH8 : (threshold <= 1000000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "edge" ) )) # Int  |->_)
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
  **  ((( &( "length" ) )) # Int  |-> (2 * n ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prison_feasible_safety_wit_4 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : ((Znth edge ww 0) > threshold)) (PreH11 : (edge < m)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (length = (2 * n ))) (PreH17 : (0 <= threshold)) (PreH18 : (threshold <= 1000000000)) (PreH19 : (0 <= edge)) (PreH20 : (edge <= m)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH22 : (PrisonSized pl sl rl )) (PreH23 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prison_feasible_safety_wit_5 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : ((Znth edge ww 0) > threshold)) (PreH11 : (edge < m)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (length = (2 * n ))) (PreH17 : (0 <= threshold)) (PreH18 : (threshold <= 1000000000)) (PreH19 : (0 <= edge)) (PreH20 : (edge <= m)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH22 : (PrisonSized pl sl rl )) (PreH23 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  “ (((Znth edge rr 0) + n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth edge rr 0) + n )) ”
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : ((Znth edge ww 0) > threshold)) (PreH11 : (edge < m)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (length = (2 * n ))) (PreH17 : (0 <= threshold)) (PreH18 : (threshold <= 1000000000)) (PreH19 : (0 <= edge)) (PreH20 : (edge <= m)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH22 : (PrisonSized pl sl rl )) (PreH23 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  “ (((Znth edge rr 0) + n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth edge rr 0) + n )) ”
).

Definition prison_feasible_safety_wit_5_split_goal_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : ((Znth edge ww 0) > threshold)) (PreH11 : (edge < m)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (length = (2 * n ))) (PreH17 : (0 <= threshold)) (PreH18 : (threshold <= 1000000000)) (PreH19 : (0 <= edge)) (PreH20 : (edge <= m)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH22 : (PrisonSized pl sl rl )) (PreH23 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  “ (((Znth edge rr 0) + n ) <= INT_MAX) ”
.

Definition prison_feasible_safety_wit_5_split_goal_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : ((Znth edge ww 0) > threshold)) (PreH11 : (edge < m)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (length = (2 * n ))) (PreH17 : (0 <= threshold)) (PreH18 : (threshold <= 1000000000)) (PreH19 : (0 <= edge)) (PreH20 : (edge <= m)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH22 : (PrisonSized pl sl rl )) (PreH23 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  “ ((INT_MIN) <= ((Znth edge rr 0) + n )) ”
.

Definition prison_feasible_safety_wit_6 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z))  (PreH1 : (PrisonSized pl1 sl1 rl1 )) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH3 : (retval <> retval_2)) (PreH4 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < length)) (PreH7 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH8 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval < length)) (PreH11 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH12 : ((Znth edge ww 0) > threshold)) (PreH13 : (edge < m)) (PreH14 : (1 <= n)) (PreH15 : (n <= 20000)) (PreH16 : (0 <= m)) (PreH17 : (m <= 100000)) (PreH18 : (length = (2 * n ))) (PreH19 : (0 <= threshold)) (PreH20 : (threshold <= 1000000000)) (PreH21 : (0 <= edge)) (PreH22 : (edge <= m)) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH24 : (PrisonSized pl sl rl )) (PreH25 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ (((Znth edge ll 0) + n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth edge ll 0) + n )) ”
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z))  (PreH1 : (PrisonSized pl1 sl1 rl1 )) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH3 : (retval <> retval_2)) (PreH4 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < length)) (PreH7 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH8 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval < length)) (PreH11 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH12 : ((Znth edge ww 0) > threshold)) (PreH13 : (edge < m)) (PreH14 : (1 <= n)) (PreH15 : (n <= 20000)) (PreH16 : (0 <= m)) (PreH17 : (m <= 100000)) (PreH18 : (length = (2 * n ))) (PreH19 : (0 <= threshold)) (PreH20 : (threshold <= 1000000000)) (PreH21 : (0 <= edge)) (PreH22 : (edge <= m)) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH24 : (PrisonSized pl sl rl )) (PreH25 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ (((Znth edge ll 0) + n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth edge ll 0) + n )) ”
).

Definition prison_feasible_safety_wit_6_split_goal_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z))  (PreH1 : (PrisonSized pl1 sl1 rl1 )) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH3 : (retval <> retval_2)) (PreH4 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < length)) (PreH7 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH8 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval < length)) (PreH11 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH12 : ((Znth edge ww 0) > threshold)) (PreH13 : (edge < m)) (PreH14 : (1 <= n)) (PreH15 : (n <= 20000)) (PreH16 : (0 <= m)) (PreH17 : (m <= 100000)) (PreH18 : (length = (2 * n ))) (PreH19 : (0 <= threshold)) (PreH20 : (threshold <= 1000000000)) (PreH21 : (0 <= edge)) (PreH22 : (edge <= m)) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH24 : (PrisonSized pl sl rl )) (PreH25 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ (((Znth edge ll 0) + n ) <= INT_MAX) ”
.

Definition prison_feasible_safety_wit_6_split_goal_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z))  (PreH1 : (PrisonSized pl1 sl1 rl1 )) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH3 : (retval <> retval_2)) (PreH4 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < length)) (PreH7 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH8 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval < length)) (PreH11 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH12 : ((Znth edge ww 0) > threshold)) (PreH13 : (edge < m)) (PreH14 : (1 <= n)) (PreH15 : (n <= 20000)) (PreH16 : (0 <= m)) (PreH17 : (m <= 100000)) (PreH18 : (length = (2 * n ))) (PreH19 : (0 <= threshold)) (PreH20 : (threshold <= 1000000000)) (PreH21 : (0 <= edge)) (PreH22 : (edge <= m)) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH24 : (PrisonSized pl sl rl )) (PreH25 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ ((INT_MIN) <= ((Znth edge ll 0) + n )) ”
.

Definition prison_feasible_safety_wit_7 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z)) (pl1_2: (@list Z)) (sl1_2: (@list Z)) (rl1_2: (@list Z))  (PreH1 : (PrisonSized pl1_2 sl1_2 rl1_2 )) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonSized pl1 sl1 rl_2 ) -> (PrisonMerge rl_2 rl1_2 length ((Znth edge ll 0) + n ) (Znth edge rr 0) ))) (PreH3 : (PrisonSized pl1 sl1 rl1 )) (PreH4 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH5 : (retval <> retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < length)) (PreH9 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH10 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH11 : (0 <= retval)) (PreH12 : (retval < length)) (PreH13 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH14 : ((Znth edge ww 0) > threshold)) (PreH15 : (edge < m)) (PreH16 : (1 <= n)) (PreH17 : (n <= 20000)) (PreH18 : (0 <= m)) (PreH19 : (m <= 100000)) (PreH20 : (length = (2 * n ))) (PreH21 : (0 <= threshold)) (PreH22 : (threshold <= 1000000000)) (PreH23 : (0 <= edge)) (PreH24 : (edge <= m)) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH26 : (PrisonSized pl sl rl )) (PreH27 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1_2 )
  **  (IntArray.full size length sl1_2 )
  **  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ ((edge + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (edge + 1 )) ”
.

Definition prison_feasible_safety_wit_8 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z)) (pl1_2: (@list Z)) (sl1_2: (@list Z)) (rl1_2: (@list Z))  (PreH1 : (PrisonSized pl1_2 sl1_2 rl1_2 )) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonSized pl1 sl1 rl_2 ) -> (PrisonMerge rl_2 rl1_2 length ((Znth edge ll 0) + n ) (Znth edge rr 0) ))) (PreH3 : (PrisonSized pl1 sl1 rl1 )) (PreH4 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH5 : (retval <> retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < length)) (PreH9 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH10 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH11 : (0 <= retval)) (PreH12 : (retval < length)) (PreH13 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH14 : ((Znth edge ww 0) > threshold)) (PreH15 : (edge < m)) (PreH16 : (1 <= n)) (PreH17 : (n <= 20000)) (PreH18 : (0 <= m)) (PreH19 : (m <= 100000)) (PreH20 : (length = (2 * n ))) (PreH21 : (0 <= threshold)) (PreH22 : (threshold <= 1000000000)) (PreH23 : (0 <= edge)) (PreH24 : (edge <= m)) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH26 : (PrisonSized pl sl rl )) (PreH27 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1_2 )
  **  (IntArray.full size length sl1_2 )
  **  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prison_feasible_safety_wit_9 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : ((Znth edge ww 0) <= threshold)) (PreH2 : (edge < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 20000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (length = (2 * n ))) (PreH8 : (0 <= threshold)) (PreH9 : (threshold <= 1000000000)) (PreH10 : (0 <= edge)) (PreH11 : (edge <= m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH13 : (PrisonSized pl sl rl )) (PreH14 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  “ ((edge + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (edge + 1 )) ”
.

Definition prison_feasible_safety_wit_10 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : ((Znth edge ww 0) <= threshold)) (PreH2 : (edge < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 20000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (length = (2 * n ))) (PreH8 : (0 <= threshold)) (PreH9 : (threshold <= 1000000000)) (PreH10 : (0 <= edge)) (PreH11 : (edge <= m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH13 : (PrisonSized pl sl rl )) (PreH14 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prison_feasible_safety_wit_11 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : (edge >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (length = (2 * n ))) (PreH7 : (0 <= threshold)) (PreH8 : (threshold <= 1000000000)) (PreH9 : (0 <= edge)) (PreH10 : (edge <= m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH12 : (PrisonSized pl sl rl )) (PreH13 : (PrisonClasses ll rr ww rl n edge threshold )),
  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prison_feasible_entail_wit_1 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z))  (PreH1 : (PrisonSized pl sl rl )) (PreH2 : forall (x : Z), (((0 <= x) /\ (x < (2 * n ))) -> (((@Znth Z) (x) (rl) (0)) = x))) (PreH3 : (1 <= n)) (PreH4 : (n <= 20000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= threshold)) (PreH8 : (threshold <= 1000000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "edge" ) )) # Int  |-> 0)
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
  **  ((( &( "length" ) )) # Int  |-> (2 * n ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z))  (rl_2: (@list Z))  (length: Z)  (edge: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (length = (2 * n )) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl_2 sl_2 rl_2 ) ”
  &&  “ (PrisonClasses ll rr ww rl_2 n edge threshold ) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent length pl_2 )
  **  (IntArray.full size length sl_2 )
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (threshold: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z))  (PreH1 : (((@Zlength Z) (ww)) = m)) (PreH2 : (((@Zlength Z) (rr)) = m)) (PreH3 : (((@Zlength Z) (ll)) = m)) (PreH4 : (((@Zlength Z) (sl)) = (2 * n ))) (PreH5 : (((@Zlength Z) (pl)) = (2 * n ))) (PreH6 : (PrisonSized pl sl rl )) (PreH7 : forall (x : Z), (((0 <= x) /\ (x < (2 * n ))) -> (((@Znth Z) (x) (rl) (0)) = x))) (PreH8 : (1 <= n)) (PreH9 : (n <= 20000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 100000)) (PreH12 : (0 <= threshold)) (PreH13 : (threshold <= 1000000000)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  TT && emp 
|--
  EX (rl_2: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (PrisonSized pl sl rl_2 ) ”
  &&  “ (PrisonClasses ll rr ww rl_2 n 0 threshold ) ”
  &&  emp
).

Definition prison_feasible_entail_wit_2_1 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z)) (pl1_2: (@list Z)) (sl1_2: (@list Z)) (rl1_2: (@list Z))  (PreH1 : (PrisonSized pl1_2 sl1_2 rl1_2 )) (PreH2 : forall (rl_3 : (@list Z)), ((PrisonSized pl1 sl1 rl_3 ) -> (PrisonMerge rl_3 rl1_2 length ((Znth edge ll 0) + n ) (Znth edge rr 0) ))) (PreH3 : (PrisonSized pl1 sl1 rl1 )) (PreH4 : forall (rl_3 : (@list Z)), ((PrisonSized pl sl rl_3 ) -> (PrisonMerge rl_3 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH5 : (retval <> retval_2)) (PreH6 : forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_3) (0))))) (PreH7 : (0 <= retval_2)) (PreH8 : (retval_2 < length)) (PreH9 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH10 : forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_3) (0))))) (PreH11 : (0 <= retval)) (PreH12 : (retval < length)) (PreH13 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH14 : ((Znth edge ww 0) > threshold)) (PreH15 : (edge < m)) (PreH16 : (1 <= n)) (PreH17 : (n <= 20000)) (PreH18 : (0 <= m)) (PreH19 : (m <= 100000)) (PreH20 : (length = (2 * n ))) (PreH21 : (0 <= threshold)) (PreH22 : (threshold <= 1000000000)) (PreH23 : (0 <= edge)) (PreH24 : (edge <= m)) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH26 : (PrisonSized pl sl rl )) (PreH27 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1_2 )
  **  (IntArray.full size length sl1_2 )
  **  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> (edge + 1 ))
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z))  (rl_2: (@list Z))  (length_2: Z)  (edge_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (length_2 = (2 * n )) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= edge_2) ”
  &&  “ (edge_2 <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl_2 sl_2 rl_2 ) ”
  &&  “ (PrisonClasses ll rr ww rl_2 n edge_2 threshold ) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length_2)
  **  ((( &( "edge" ) )) # Int  |-> edge_2)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent length_2 pl_2 )
  **  (IntArray.full size length_2 sl_2 )
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z)) (pl1_2: (@list Z)) (sl1_2: (@list Z)) (rl1_2: (@list Z))  (PreH1 : (((@Zlength Z) (ww)) = m)) (PreH2 : (((@Zlength Z) (ll)) = m)) (PreH3 : (((@Zlength Z) (rr)) = m)) (PreH4 : (((@Zlength Z) (sl1_2)) = length)) (PreH5 : (((@Zlength Z) (pl1_2)) = length)) (PreH6 : (PrisonSized pl1_2 sl1_2 rl1_2 )) (PreH7 : forall (rl_3 : (@list Z)), ((PrisonSized pl1 sl1 rl_3 ) -> (PrisonMerge rl_3 rl1_2 length ((Znth edge ll 0) + n ) (Znth edge rr 0) ))) (PreH8 : (PrisonSized pl1 sl1 rl1 )) (PreH9 : forall (rl_3 : (@list Z)), ((PrisonSized pl sl rl_3 ) -> (PrisonMerge rl_3 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH10 : (retval <> retval_2)) (PreH11 : forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_3) (0))))) (PreH12 : (0 <= retval_2)) (PreH13 : (retval_2 < length)) (PreH14 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH15 : forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_3) (0))))) (PreH16 : (0 <= retval)) (PreH17 : (retval < length)) (PreH18 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH19 : ((Znth edge ww 0) > threshold)) (PreH20 : (edge < m)) (PreH21 : (1 <= n)) (PreH22 : (n <= 20000)) (PreH23 : (0 <= m)) (PreH24 : (m <= 100000)) (PreH25 : (length = (2 * n ))) (PreH26 : (0 <= threshold)) (PreH27 : (threshold <= 1000000000)) (PreH28 : (0 <= edge)) (PreH29 : (edge <= m)) (PreH30 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH31 : (PrisonSized pl sl rl )) (PreH32 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1_2 )
  **  (IntArray.full size length sl1_2 )
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z))  (rl_2: (@list Z)) ,
  “ (length = (2 * n )) ”
  &&  “ (length = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= (edge + 1 )) ”
  &&  “ ((edge + 1 ) <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl_2 sl_2 rl_2 ) ”
  &&  “ (PrisonClasses ll rr ww rl_2 n (edge + 1 ) threshold ) ”
  &&  (IntArray.full parent (2 * n ) pl_2 )
  **  (IntArray.full size (2 * n ) sl_2 )
).

Definition prison_feasible_entail_wit_2_2 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : ((Znth edge ww 0) <= threshold)) (PreH2 : (edge < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 20000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (length = (2 * n ))) (PreH8 : (0 <= threshold)) (PreH9 : (threshold <= 1000000000)) (PreH10 : (0 <= edge)) (PreH11 : (edge <= m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH13 : (PrisonSized pl sl rl )) (PreH14 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> (edge + 1 ))
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z))  (rl_2: (@list Z))  (length_2: Z)  (edge_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (length_2 = (2 * n )) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= edge_2) ”
  &&  “ (edge_2 <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl_2 sl_2 rl_2 ) ”
  &&  “ (PrisonClasses ll rr ww rl_2 n edge_2 threshold ) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length_2)
  **  ((( &( "edge" ) )) # Int  |-> edge_2)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent length_2 pl_2 )
  **  (IntArray.full size length_2 sl_2 )
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : (((@Zlength Z) (sl)) = length)) (PreH2 : (((@Zlength Z) (pl)) = length)) (PreH3 : (((@Zlength Z) (rr)) = m)) (PreH4 : (((@Zlength Z) (ll)) = m)) (PreH5 : (((@Zlength Z) (ww)) = m)) (PreH6 : ((Znth edge ww 0) <= threshold)) (PreH7 : (edge < m)) (PreH8 : (1 <= n)) (PreH9 : (n <= 20000)) (PreH10 : (0 <= m)) (PreH11 : (m <= 100000)) (PreH12 : (length = (2 * n ))) (PreH13 : (0 <= threshold)) (PreH14 : (threshold <= 1000000000)) (PreH15 : (0 <= edge)) (PreH16 : (edge <= m)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH18 : (PrisonSized pl sl rl )) (PreH19 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z))  (rl_2: (@list Z)) ,
  “ (length = (2 * n )) ”
  &&  “ (length = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= (edge + 1 )) ”
  &&  “ ((edge + 1 ) <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl_2 sl_2 rl_2 ) ”
  &&  “ (PrisonClasses ll rr ww rl_2 n (edge + 1 ) threshold ) ”
  &&  (IntArray.full parent (2 * n ) pl_2 )
  **  (IntArray.full size (2 * n ) sl_2 )
).

Definition prison_feasible_return_wit_1 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : (edge >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (length = (2 * n ))) (PreH7 : (0 <= threshold)) (PreH8 : (threshold <= 1000000000)) (PreH9 : (0 <= edge)) (PreH10 : (edge <= m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH12 : (PrisonSized pl sl rl )) (PreH13 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z)) ,
  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((1 = 1) -> (PrisonFeasible ll rr ww n threshold )) ”
  &&  “ ((1 = 0) -> ~((PrisonFeasible ll rr ww n threshold ))) ”
  &&  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl_2 )
  **  (IntArray.full size (2 * n ) sl_2 )
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : (edge >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (length = (2 * n ))) (PreH7 : (0 <= threshold)) (PreH8 : (threshold <= 1000000000)) (PreH9 : (0 <= edge)) (PreH10 : (edge <= m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH12 : (PrisonSized pl sl rl )) (PreH13 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z)) ,
  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((1 = 1) -> (PrisonFeasible ll rr ww n threshold )) ”
  &&  “ ((1 = 0) -> ~((PrisonFeasible ll rr ww n threshold ))) ”
  &&  (IntArray.full parent (2 * n ) pl_2 )
  **  (IntArray.full size (2 * n ) sl_2 )
).

Definition prison_feasible_return_wit_2 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : ((Znth edge ww 0) > threshold)) (PreH11 : (edge < m)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (length = (2 * n ))) (PreH17 : (0 <= threshold)) (PreH18 : (threshold <= 1000000000)) (PreH19 : (0 <= edge)) (PreH20 : (edge <= m)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH22 : (PrisonSized pl sl rl )) (PreH23 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
  **  (IntArray.full size length sl )
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 1) -> (PrisonFeasible ll rr ww n threshold )) ”
  &&  “ ((0 = 0) -> ~((PrisonFeasible ll rr ww n threshold ))) ”
  &&  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl_2 )
  **  (IntArray.full size (2 * n ) sl_2 )
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : ((Znth edge ww 0) > threshold)) (PreH11 : (edge < m)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (length = (2 * n ))) (PreH17 : (0 <= threshold)) (PreH18 : (threshold <= 1000000000)) (PreH19 : (0 <= edge)) (PreH20 : (edge <= m)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH22 : (PrisonSized pl sl rl )) (PreH23 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 1) -> (PrisonFeasible ll rr ww n threshold )) ”
  &&  “ ((0 = 0) -> ~((PrisonFeasible ll rr ww n threshold ))) ”
  &&  (IntArray.full parent (2 * n ) pl_2 )
  **  (IntArray.full size (2 * n ) sl_2 )
).

Definition prison_feasible_partial_solve_wit_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (oldp: (@list Z)) (olds: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (0 <= threshold)) (PreH6 : (threshold <= 1000000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) oldp )
  **  (IntArray.full size (2 * n ) olds )
|--
  “ (1 <= (2 * n )) ”
  &&  “ ((2 * n ) <= 40000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  (IntArray.full parent (2 * n ) oldp )
  **  (IntArray.full size (2 * n ) olds )
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
.

Definition prison_feasible_partial_solve_wit_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : (edge < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (length = (2 * n ))) (PreH7 : (0 <= threshold)) (PreH8 : (threshold <= 1000000000)) (PreH9 : (0 <= edge)) (PreH10 : (edge <= m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH12 : (PrisonSized pl sl rl )) (PreH13 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  “ (edge < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (length = (2 * n )) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  “ (PrisonClasses ll rr ww rl n edge threshold ) ”
  &&  (((weight + (edge * sizeof(INT)))) # Int  |-> (Znth edge ww 0))
  **  (IntArray.missing_i weight edge 0 m ww )
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
.

Definition prison_feasible_partial_solve_wit_3 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : ((Znth edge ww 0) > threshold)) (PreH2 : (edge < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 20000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (length = (2 * n ))) (PreH8 : (0 <= threshold)) (PreH9 : (threshold <= 1000000000)) (PreH10 : (0 <= edge)) (PreH11 : (edge <= m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH13 : (PrisonSized pl sl rl )) (PreH14 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full weight m ww )
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  “ ((Znth edge ww 0) > threshold) ”
  &&  “ (edge < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (length = (2 * n )) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  “ (PrisonClasses ll rr ww rl n edge threshold ) ”
  &&  (((left + (edge * sizeof(INT)))) # Int  |-> (Znth edge ll 0))
  **  (IntArray.missing_i left edge 0 m ll )
  **  (IntArray.full weight m ww )
  **  (IntArray.full right m rr )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
.

Definition prison_feasible_partial_solve_wit_4 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : ((Znth edge ww 0) > threshold)) (PreH2 : (edge < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 20000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (length = (2 * n ))) (PreH8 : (0 <= threshold)) (PreH9 : (threshold <= 1000000000)) (PreH10 : (0 <= edge)) (PreH11 : (edge <= m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH13 : (PrisonSized pl sl rl )) (PreH14 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
  **  (IntArray.full right m rr )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  “ ((Znth edge ww 0) > threshold) ”
  &&  “ (edge < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (length = (2 * n )) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  “ (PrisonClasses ll rr ww rl n edge threshold ) ”
  &&  (((right + (edge * sizeof(INT)))) # Int  |-> (Znth edge rr 0))
  **  (IntArray.missing_i right edge 0 m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
.

Definition prison_feasible_partial_solve_wit_5_pure :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : ((Znth edge ww 0) > threshold)) (PreH2 : (edge < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 20000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (length = (2 * n ))) (PreH8 : (0 <= threshold)) (PreH9 : (threshold <= 1000000000)) (PreH10 : (0 <= edge)) (PreH11 : (edge <= m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH13 : (PrisonSized pl sl rl )) (PreH14 : (PrisonClasses ll rr ww rl n edge threshold )),
  ((( &( "root_u" ) )) # Int  |->_)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (PrisonForest pl rl_2 ) ”
  &&  “ ((Znth edge ll 0) < (2 * n )) ”
  &&  “ (0 <= (Znth edge ll 0)) ”
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (edge >= INT_MIN)) (PreH9 : (length >= INT_MIN)) (PreH10 : (threshold >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : ((Znth edge ll 0) >= INT_MIN)) (PreH14 : ((Znth edge rr 0) >= INT_MIN)) (PreH15 : ((Znth edge ww 0) > threshold)) (PreH16 : (edge < m)) (PreH17 : (1 <= n)) (PreH18 : (n <= 20000)) (PreH19 : (0 <= m)) (PreH20 : (m <= 100000)) (PreH21 : (length = (2 * n ))) (PreH22 : (0 <= threshold)) (PreH23 : (threshold <= 1000000000)) (PreH24 : (0 <= edge)) (PreH25 : (edge <= m)) (PreH26 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH27 : (PrisonSized pl sl rl )) (PreH28 : (PrisonClasses ll rr ww rl n edge threshold )),
  ((( &( "root_u" ) )) # Int  |->_)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (PrisonForest pl rl_2 ) ”
  &&  “ ((Znth edge ll 0) < (2 * n )) ”
  &&  “ (0 <= (Znth edge ll 0)) ”
).

Definition prison_feasible_partial_solve_wit_5_aux :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z)  (PreH1 : ((Znth edge ww 0) > threshold)) (PreH2 : (edge < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 20000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (length = (2 * n ))) (PreH8 : (0 <= threshold)) (PreH9 : (threshold <= 1000000000)) (PreH10 : (0 <= edge)) (PreH11 : (edge <= m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH13 : (PrisonSized pl sl rl )) (PreH14 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= (Znth edge ll 0)) ”
  &&  “ ((Znth edge ll 0) < length) ”
  &&  “ (PrisonForest pl rl_2 ) ”
  &&  “ ((Znth edge ww 0) > threshold) ”
  &&  “ (edge < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (length = (2 * n )) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  “ (PrisonClasses ll rr ww rl n edge threshold ) ”
  &&  (IntArray.full parent length pl )
  **  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
  **  (IntArray.full size length sl )
.

Definition prison_feasible_partial_solve_wit_5 := prison_feasible_partial_solve_wit_5_pure -> prison_feasible_partial_solve_wit_5_aux.

Definition prison_feasible_partial_solve_wit_6_pure :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z)  (PreH1 : forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_3) (0))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < length)) (PreH4 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH5 : ((Znth edge ww 0) > threshold)) (PreH6 : (edge < m)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 100000)) (PreH11 : (length = (2 * n ))) (PreH12 : (0 <= threshold)) (PreH13 : (threshold <= 1000000000)) (PreH14 : (0 <= edge)) (PreH15 : (edge <= m)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH17 : (PrisonSized pl sl rl )) (PreH18 : (PrisonClasses ll rr ww rl n edge threshold )),
  ((( &( "root_v" ) )) # Int  |->_)
  **  (IntArray.full parent length pl )
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (PrisonForest pl rl_2 ) ”
  &&  “ ((Znth edge rr 0) < (2 * n )) ”
  &&  “ (0 <= (Znth edge rr 0)) ”
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z)  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (edge >= INT_MIN)) (PreH10 : (length >= INT_MIN)) (PreH11 : (threshold >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : ((Znth edge ll 0) >= INT_MIN)) (PreH15 : ((Znth edge rr 0) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_3) (0))))) (PreH18 : (0 <= retval)) (PreH19 : (retval < length)) (PreH20 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH21 : ((Znth edge ww 0) > threshold)) (PreH22 : (edge < m)) (PreH23 : (1 <= n)) (PreH24 : (n <= 20000)) (PreH25 : (0 <= m)) (PreH26 : (m <= 100000)) (PreH27 : (length = (2 * n ))) (PreH28 : (0 <= threshold)) (PreH29 : (threshold <= 1000000000)) (PreH30 : (0 <= edge)) (PreH31 : (edge <= m)) (PreH32 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH33 : (PrisonSized pl sl rl )) (PreH34 : (PrisonClasses ll rr ww rl n edge threshold )),
  ((( &( "root_v" ) )) # Int  |->_)
  **  (IntArray.full parent length pl )
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (PrisonForest pl rl_2 ) ”
  &&  “ ((Znth edge rr 0) < (2 * n )) ”
  &&  “ (0 <= (Znth edge rr 0)) ”
).

Definition prison_feasible_partial_solve_wit_6_aux :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z)  (PreH1 : forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_3) (0))))) (PreH2 : (0 <= retval)) (PreH3 : (retval < length)) (PreH4 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH5 : ((Znth edge ww 0) > threshold)) (PreH6 : (edge < m)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 100000)) (PreH11 : (length = (2 * n ))) (PreH12 : (0 <= threshold)) (PreH13 : (threshold <= 1000000000)) (PreH14 : (0 <= edge)) (PreH15 : (edge <= m)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH17 : (PrisonSized pl sl rl )) (PreH18 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
  **  (IntArray.full size length sl )
|--
  EX (rl_2: (@list Z)) ,
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= (Znth edge rr 0)) ”
  &&  “ ((Znth edge rr 0) < length) ”
  &&  “ (PrisonForest pl rl_2 ) ”
  &&  “ forall (rl_3 : (@list Z)), ((PrisonForest pl rl_3 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_3) (0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (((@Znth Z) (retval) (pl) (0)) = retval) ”
  &&  “ ((Znth edge ww 0) > threshold) ”
  &&  “ (edge < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (length = (2 * n )) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  “ (PrisonClasses ll rr ww rl n edge threshold ) ”
  &&  (IntArray.full parent length pl )
  **  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
  **  (IntArray.full size length sl )
.

Definition prison_feasible_partial_solve_wit_6 := prison_feasible_partial_solve_wit_6_pure -> prison_feasible_partial_solve_wit_6_aux.

Definition prison_feasible_partial_solve_wit_7_pure :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : ((Znth edge ww 0) > threshold)) (PreH11 : (edge < m)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (length = (2 * n ))) (PreH17 : (0 <= threshold)) (PreH18 : (threshold <= 1000000000)) (PreH19 : (0 <= edge)) (PreH20 : (edge <= m)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH22 : (PrisonSized pl sl rl )) (PreH23 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  “ (((Znth edge rr 0) + n ) < (2 * n )) ”
  &&  “ (0 <= ((Znth edge rr 0) + n )) ”
  &&  “ ((Znth edge ll 0) < (2 * n )) ”
  &&  “ (0 <= (Znth edge ll 0)) ”
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval_2 <= INT_MAX)) (PreH10 : (edge >= INT_MIN)) (PreH11 : (length >= INT_MIN)) (PreH12 : (threshold >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth edge ll 0) >= INT_MIN)) (PreH16 : ((Znth edge rr 0) >= INT_MIN)) (PreH17 : (retval >= INT_MIN)) (PreH18 : (retval_2 >= INT_MIN)) (PreH19 : (retval <> retval_2)) (PreH20 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH21 : (0 <= retval_2)) (PreH22 : (retval_2 < length)) (PreH23 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH24 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH25 : (0 <= retval)) (PreH26 : (retval < length)) (PreH27 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH28 : ((Znth edge ww 0) > threshold)) (PreH29 : (edge < m)) (PreH30 : (1 <= n)) (PreH31 : (n <= 20000)) (PreH32 : (0 <= m)) (PreH33 : (m <= 100000)) (PreH34 : (length = (2 * n ))) (PreH35 : (0 <= threshold)) (PreH36 : (threshold <= 1000000000)) (PreH37 : (0 <= edge)) (PreH38 : (edge <= m)) (PreH39 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH40 : (PrisonSized pl sl rl )) (PreH41 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  “ (0 <= (Znth edge ll 0)) ”
  &&  “ ((Znth edge ll 0) < (2 * n )) ”
  &&  “ (0 <= ((Znth edge rr 0) + n )) ”
  &&  “ (((Znth edge rr 0) + n ) < (2 * n )) ”
).

Definition prison_feasible_partial_solve_wit_7_pure_split_goal_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval_2 <= INT_MAX)) (PreH10 : (edge >= INT_MIN)) (PreH11 : (length >= INT_MIN)) (PreH12 : (threshold >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth edge ll 0) >= INT_MIN)) (PreH16 : ((Znth edge rr 0) >= INT_MIN)) (PreH17 : (retval >= INT_MIN)) (PreH18 : (retval_2 >= INT_MIN)) (PreH19 : (retval <> retval_2)) (PreH20 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH21 : (0 <= retval_2)) (PreH22 : (retval_2 < length)) (PreH23 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH24 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH25 : (0 <= retval)) (PreH26 : (retval < length)) (PreH27 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH28 : ((Znth edge ww 0) > threshold)) (PreH29 : (edge < m)) (PreH30 : (1 <= n)) (PreH31 : (n <= 20000)) (PreH32 : (0 <= m)) (PreH33 : (m <= 100000)) (PreH34 : (length = (2 * n ))) (PreH35 : (0 <= threshold)) (PreH36 : (threshold <= 1000000000)) (PreH37 : (0 <= edge)) (PreH38 : (edge <= m)) (PreH39 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH40 : (PrisonSized pl sl rl )) (PreH41 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  “ (0 <= (Znth edge ll 0)) ”
.

Definition prison_feasible_partial_solve_wit_7_pure_split_goal_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval_2 <= INT_MAX)) (PreH10 : (edge >= INT_MIN)) (PreH11 : (length >= INT_MIN)) (PreH12 : (threshold >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth edge ll 0) >= INT_MIN)) (PreH16 : ((Znth edge rr 0) >= INT_MIN)) (PreH17 : (retval >= INT_MIN)) (PreH18 : (retval_2 >= INT_MIN)) (PreH19 : (retval <> retval_2)) (PreH20 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH21 : (0 <= retval_2)) (PreH22 : (retval_2 < length)) (PreH23 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH24 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH25 : (0 <= retval)) (PreH26 : (retval < length)) (PreH27 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH28 : ((Znth edge ww 0) > threshold)) (PreH29 : (edge < m)) (PreH30 : (1 <= n)) (PreH31 : (n <= 20000)) (PreH32 : (0 <= m)) (PreH33 : (m <= 100000)) (PreH34 : (length = (2 * n ))) (PreH35 : (0 <= threshold)) (PreH36 : (threshold <= 1000000000)) (PreH37 : (0 <= edge)) (PreH38 : (edge <= m)) (PreH39 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH40 : (PrisonSized pl sl rl )) (PreH41 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  “ ((Znth edge ll 0) < (2 * n )) ”
.

Definition prison_feasible_partial_solve_wit_7_pure_split_goal_3 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval_2 <= INT_MAX)) (PreH10 : (edge >= INT_MIN)) (PreH11 : (length >= INT_MIN)) (PreH12 : (threshold >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth edge ll 0) >= INT_MIN)) (PreH16 : ((Znth edge rr 0) >= INT_MIN)) (PreH17 : (retval >= INT_MIN)) (PreH18 : (retval_2 >= INT_MIN)) (PreH19 : (retval <> retval_2)) (PreH20 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH21 : (0 <= retval_2)) (PreH22 : (retval_2 < length)) (PreH23 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH24 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH25 : (0 <= retval)) (PreH26 : (retval < length)) (PreH27 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH28 : ((Znth edge ww 0) > threshold)) (PreH29 : (edge < m)) (PreH30 : (1 <= n)) (PreH31 : (n <= 20000)) (PreH32 : (0 <= m)) (PreH33 : (m <= 100000)) (PreH34 : (length = (2 * n ))) (PreH35 : (0 <= threshold)) (PreH36 : (threshold <= 1000000000)) (PreH37 : (0 <= edge)) (PreH38 : (edge <= m)) (PreH39 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH40 : (PrisonSized pl sl rl )) (PreH41 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  “ (0 <= ((Znth edge rr 0) + n )) ”
.

Definition prison_feasible_partial_solve_wit_7_pure_split_goal_4 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval_2 <= INT_MAX)) (PreH10 : (edge >= INT_MIN)) (PreH11 : (length >= INT_MIN)) (PreH12 : (threshold >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth edge ll 0) >= INT_MIN)) (PreH16 : ((Znth edge rr 0) >= INT_MIN)) (PreH17 : (retval >= INT_MIN)) (PreH18 : (retval_2 >= INT_MIN)) (PreH19 : (retval <> retval_2)) (PreH20 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH21 : (0 <= retval_2)) (PreH22 : (retval_2 < length)) (PreH23 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH24 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH25 : (0 <= retval)) (PreH26 : (retval < length)) (PreH27 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH28 : ((Znth edge ww 0) > threshold)) (PreH29 : (edge < m)) (PreH30 : (1 <= n)) (PreH31 : (n <= 20000)) (PreH32 : (0 <= m)) (PreH33 : (m <= 100000)) (PreH34 : (length = (2 * n ))) (PreH35 : (0 <= threshold)) (PreH36 : (threshold <= 1000000000)) (PreH37 : (0 <= edge)) (PreH38 : (edge <= m)) (PreH39 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH40 : (PrisonSized pl sl rl )) (PreH41 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full size length sl )
|--
  “ (((Znth edge rr 0) + n ) < (2 * n )) ”
.

Definition prison_feasible_partial_solve_wit_7_aux :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <> retval_2)) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < length)) (PreH5 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH6 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval < length)) (PreH9 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH10 : ((Znth edge ww 0) > threshold)) (PreH11 : (edge < m)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (length = (2 * n ))) (PreH17 : (0 <= threshold)) (PreH18 : (threshold <= 1000000000)) (PreH19 : (0 <= edge)) (PreH20 : (edge <= m)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH22 : (PrisonSized pl sl rl )) (PreH23 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl )
  **  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
  **  (IntArray.full size length sl )
|--
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= (Znth edge ll 0)) ”
  &&  “ ((Znth edge ll 0) < length) ”
  &&  “ (0 <= ((Znth edge rr 0) + n )) ”
  &&  “ (((Znth edge rr 0) + n ) < length) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  “ (retval <> retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0)))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < length) ”
  &&  “ (((@Znth Z) (retval_2) (pl) (0)) = retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (((@Znth Z) (retval) (pl) (0)) = retval) ”
  &&  “ ((Znth edge ww 0) > threshold) ”
  &&  “ (edge < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (length = (2 * n )) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  “ (PrisonClasses ll rr ww rl n edge threshold ) ”
  &&  (IntArray.full parent length pl )
  **  (IntArray.full size length sl )
  **  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
.

Definition prison_feasible_partial_solve_wit_7 := prison_feasible_partial_solve_wit_7_pure -> prison_feasible_partial_solve_wit_7_aux.

Definition prison_feasible_partial_solve_wit_8_pure :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z))  (PreH1 : (PrisonSized pl1 sl1 rl1 )) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH3 : (retval <> retval_2)) (PreH4 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < length)) (PreH7 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH8 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval < length)) (PreH11 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH12 : ((Znth edge ww 0) > threshold)) (PreH13 : (edge < m)) (PreH14 : (1 <= n)) (PreH15 : (n <= 20000)) (PreH16 : (0 <= m)) (PreH17 : (m <= 100000)) (PreH18 : (length = (2 * n ))) (PreH19 : (0 <= threshold)) (PreH20 : (threshold <= 1000000000)) (PreH21 : (0 <= edge)) (PreH22 : (edge <= m)) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH24 : (PrisonSized pl sl rl )) (PreH25 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ ((Znth edge rr 0) < (2 * n )) ”
  &&  “ (0 <= (Znth edge rr 0)) ”
  &&  “ (((Znth edge ll 0) + n ) < (2 * n )) ”
  &&  “ (0 <= ((Znth edge ll 0) + n )) ”
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z))  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval_2 <= INT_MAX)) (PreH10 : (edge >= INT_MIN)) (PreH11 : (length >= INT_MIN)) (PreH12 : (threshold >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth edge ll 0) >= INT_MIN)) (PreH16 : ((Znth edge rr 0) >= INT_MIN)) (PreH17 : (retval >= INT_MIN)) (PreH18 : (retval_2 >= INT_MIN)) (PreH19 : (PrisonSized pl1 sl1 rl1 )) (PreH20 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH21 : (retval <> retval_2)) (PreH22 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH23 : (0 <= retval_2)) (PreH24 : (retval_2 < length)) (PreH25 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH26 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH27 : (0 <= retval)) (PreH28 : (retval < length)) (PreH29 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH30 : ((Znth edge ww 0) > threshold)) (PreH31 : (edge < m)) (PreH32 : (1 <= n)) (PreH33 : (n <= 20000)) (PreH34 : (0 <= m)) (PreH35 : (m <= 100000)) (PreH36 : (length = (2 * n ))) (PreH37 : (0 <= threshold)) (PreH38 : (threshold <= 1000000000)) (PreH39 : (0 <= edge)) (PreH40 : (edge <= m)) (PreH41 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH42 : (PrisonSized pl sl rl )) (PreH43 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ (0 <= ((Znth edge ll 0) + n )) ”
  &&  “ (((Znth edge ll 0) + n ) < (2 * n )) ”
  &&  “ (0 <= (Znth edge rr 0)) ”
  &&  “ ((Znth edge rr 0) < (2 * n )) ”
).

Definition prison_feasible_partial_solve_wit_8_pure_split_goal_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z))  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval_2 <= INT_MAX)) (PreH10 : (edge >= INT_MIN)) (PreH11 : (length >= INT_MIN)) (PreH12 : (threshold >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth edge ll 0) >= INT_MIN)) (PreH16 : ((Znth edge rr 0) >= INT_MIN)) (PreH17 : (retval >= INT_MIN)) (PreH18 : (retval_2 >= INT_MIN)) (PreH19 : (PrisonSized pl1 sl1 rl1 )) (PreH20 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH21 : (retval <> retval_2)) (PreH22 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH23 : (0 <= retval_2)) (PreH24 : (retval_2 < length)) (PreH25 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH26 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH27 : (0 <= retval)) (PreH28 : (retval < length)) (PreH29 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH30 : ((Znth edge ww 0) > threshold)) (PreH31 : (edge < m)) (PreH32 : (1 <= n)) (PreH33 : (n <= 20000)) (PreH34 : (0 <= m)) (PreH35 : (m <= 100000)) (PreH36 : (length = (2 * n ))) (PreH37 : (0 <= threshold)) (PreH38 : (threshold <= 1000000000)) (PreH39 : (0 <= edge)) (PreH40 : (edge <= m)) (PreH41 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH42 : (PrisonSized pl sl rl )) (PreH43 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ (0 <= ((Znth edge ll 0) + n )) ”
.

Definition prison_feasible_partial_solve_wit_8_pure_split_goal_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z))  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval_2 <= INT_MAX)) (PreH10 : (edge >= INT_MIN)) (PreH11 : (length >= INT_MIN)) (PreH12 : (threshold >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth edge ll 0) >= INT_MIN)) (PreH16 : ((Znth edge rr 0) >= INT_MIN)) (PreH17 : (retval >= INT_MIN)) (PreH18 : (retval_2 >= INT_MIN)) (PreH19 : (PrisonSized pl1 sl1 rl1 )) (PreH20 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH21 : (retval <> retval_2)) (PreH22 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH23 : (0 <= retval_2)) (PreH24 : (retval_2 < length)) (PreH25 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH26 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH27 : (0 <= retval)) (PreH28 : (retval < length)) (PreH29 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH30 : ((Znth edge ww 0) > threshold)) (PreH31 : (edge < m)) (PreH32 : (1 <= n)) (PreH33 : (n <= 20000)) (PreH34 : (0 <= m)) (PreH35 : (m <= 100000)) (PreH36 : (length = (2 * n ))) (PreH37 : (0 <= threshold)) (PreH38 : (threshold <= 1000000000)) (PreH39 : (0 <= edge)) (PreH40 : (edge <= m)) (PreH41 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH42 : (PrisonSized pl sl rl )) (PreH43 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ (((Znth edge ll 0) + n ) < (2 * n )) ”
.

Definition prison_feasible_partial_solve_wit_8_pure_split_goal_3 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z))  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval_2 <= INT_MAX)) (PreH10 : (edge >= INT_MIN)) (PreH11 : (length >= INT_MIN)) (PreH12 : (threshold >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth edge ll 0) >= INT_MIN)) (PreH16 : ((Znth edge rr 0) >= INT_MIN)) (PreH17 : (retval >= INT_MIN)) (PreH18 : (retval_2 >= INT_MIN)) (PreH19 : (PrisonSized pl1 sl1 rl1 )) (PreH20 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH21 : (retval <> retval_2)) (PreH22 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH23 : (0 <= retval_2)) (PreH24 : (retval_2 < length)) (PreH25 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH26 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH27 : (0 <= retval)) (PreH28 : (retval < length)) (PreH29 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH30 : ((Znth edge ww 0) > threshold)) (PreH31 : (edge < m)) (PreH32 : (1 <= n)) (PreH33 : (n <= 20000)) (PreH34 : (0 <= m)) (PreH35 : (m <= 100000)) (PreH36 : (length = (2 * n ))) (PreH37 : (0 <= threshold)) (PreH38 : (threshold <= 1000000000)) (PreH39 : (0 <= edge)) (PreH40 : (edge <= m)) (PreH41 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH42 : (PrisonSized pl sl rl )) (PreH43 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ (0 <= (Znth edge rr 0)) ”
.

Definition prison_feasible_partial_solve_wit_8_pure_split_goal_4 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z))  (PreH1 : (edge <= INT_MAX)) (PreH2 : (length <= INT_MAX)) (PreH3 : (threshold <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth edge ll 0) <= INT_MAX)) (PreH7 : ((Znth edge rr 0) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval_2 <= INT_MAX)) (PreH10 : (edge >= INT_MIN)) (PreH11 : (length >= INT_MIN)) (PreH12 : (threshold >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth edge ll 0) >= INT_MIN)) (PreH16 : ((Znth edge rr 0) >= INT_MIN)) (PreH17 : (retval >= INT_MIN)) (PreH18 : (retval_2 >= INT_MIN)) (PreH19 : (PrisonSized pl1 sl1 rl1 )) (PreH20 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH21 : (retval <> retval_2)) (PreH22 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH23 : (0 <= retval_2)) (PreH24 : (retval_2 < length)) (PreH25 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH26 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH27 : (0 <= retval)) (PreH28 : (retval < length)) (PreH29 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH30 : ((Znth edge ww 0) > threshold)) (PreH31 : (edge < m)) (PreH32 : (1 <= n)) (PreH33 : (n <= 20000)) (PreH34 : (0 <= m)) (PreH35 : (m <= 100000)) (PreH36 : (length = (2 * n ))) (PreH37 : (0 <= threshold)) (PreH38 : (threshold <= 1000000000)) (PreH39 : (0 <= edge)) (PreH40 : (edge <= m)) (PreH41 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH42 : (PrisonSized pl sl rl )) (PreH43 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  ((( &( "root_v" ) )) # Int  |-> retval_2)
  **  ((( &( "root_u" ) )) # Int  |-> retval)
  **  (IntArray.full right m rr )
  **  ((( &( "v" ) )) # Int  |-> (Znth edge rr 0))
  **  (IntArray.full left m ll )
  **  ((( &( "u" ) )) # Int  |-> (Znth edge ll 0))
  **  (IntArray.full weight m ww )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "threshold" ) )) # Int  |-> threshold)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "edge" ) )) # Int  |-> edge)
|--
  “ ((Znth edge rr 0) < (2 * n )) ”
.

Definition prison_feasible_partial_solve_wit_8_aux :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (threshold: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (rl: (@list Z)) (length: Z) (edge: Z) (retval: Z) (retval_2: Z) (pl1: (@list Z)) (sl1: (@list Z)) (rl1: (@list Z))  (PreH1 : (PrisonSized pl1 sl1 rl1 )) (PreH2 : forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) ))) (PreH3 : (retval <> retval_2)) (PreH4 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0))))) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 < length)) (PreH7 : (((@Znth Z) (retval_2) (pl) (0)) = retval_2)) (PreH8 : forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval < length)) (PreH11 : (((@Znth Z) (retval) (pl) (0)) = retval)) (PreH12 : ((Znth edge ww 0) > threshold)) (PreH13 : (edge < m)) (PreH14 : (1 <= n)) (PreH15 : (n <= 20000)) (PreH16 : (0 <= m)) (PreH17 : (m <= 100000)) (PreH18 : (length = (2 * n ))) (PreH19 : (0 <= threshold)) (PreH20 : (threshold <= 1000000000)) (PreH21 : (0 <= edge)) (PreH22 : (edge <= m)) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH24 : (PrisonSized pl sl rl )) (PreH25 : (PrisonClasses ll rr ww rl n edge threshold )),
  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
|--
  “ (1 <= length) ”
  &&  “ (length <= 40000) ”
  &&  “ (0 <= ((Znth edge ll 0) + n )) ”
  &&  “ (((Znth edge ll 0) + n ) < length) ”
  &&  “ (0 <= (Znth edge rr 0)) ”
  &&  “ ((Znth edge rr 0) < length) ”
  &&  “ (PrisonSized pl1 sl1 rl1 ) ”
  &&  “ (PrisonSized pl1 sl1 rl1 ) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonSized pl sl rl_2 ) -> (PrisonMerge rl_2 rl1 length (Znth edge ll 0) ((Znth edge rr 0) + n ) )) ”
  &&  “ (retval <> retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval_2 = ((@Znth Z) ((Znth edge rr 0)) (rl_2) (0)))) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < length) ”
  &&  “ (((@Znth Z) (retval_2) (pl) (0)) = retval_2) ”
  &&  “ forall (rl_2 : (@list Z)), ((PrisonForest pl rl_2 ) -> (retval = ((@Znth Z) ((Znth edge ll 0)) (rl_2) (0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < length) ”
  &&  “ (((@Znth Z) (retval) (pl) (0)) = retval) ”
  &&  “ ((Znth edge ww 0) > threshold) ”
  &&  “ (edge < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (length = (2 * n )) ”
  &&  “ (0 <= threshold) ”
  &&  “ (threshold <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (PrisonSized pl sl rl ) ”
  &&  “ (PrisonClasses ll rr ww rl n edge threshold ) ”
  &&  (IntArray.full parent length pl1 )
  **  (IntArray.full size length sl1 )
  **  (IntArray.full right m rr )
  **  (IntArray.full left m ll )
  **  (IntArray.full weight m ww )
.

Definition prison_feasible_partial_solve_wit_8 := prison_feasible_partial_solve_wit_8_pure -> prison_feasible_partial_solve_wit_8_aux.

(*----- Function prison_conflicts -----*)

Definition prison_conflicts_safety_wit_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (oldp: (@list Z)) (olds: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH6 : forall (i : Z), forall (j : Z), ((((0 <= i) /\ (i < j)) /\ (j < m)) -> ((((@Znth Z) (i) (ll) (0)) <> ((@Znth Z) (j) (ll) (0))) \/ (((@Znth Z) (i) (rr) (0)) <> ((@Znth Z) (j) (rr) (0)))))),
  ((( &( "low" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) oldp )
  **  (IntArray.full size (2 * n ) olds )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prison_conflicts_safety_wit_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (oldp: (@list Z)) (olds: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH6 : forall (i : Z), forall (j : Z), ((((0 <= i) /\ (i < j)) /\ (j < m)) -> ((((@Znth Z) (i) (ll) (0)) <> ((@Znth Z) (j) (ll) (0))) \/ (((@Znth Z) (i) (rr) (0)) <> ((@Znth Z) (j) (rr) (0)))))),
  ((( &( "high" ) )) # Int  |->_)
  **  ((( &( "low" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) oldp )
  **  (IntArray.full size (2 * n ) olds )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prison_conflicts_safety_wit_3 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (low < high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ ((low + ((high - low ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low + ((high - low ) ÷ 2 ) )) ”
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (low < high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ ((low + ((high - low ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low + ((high - low ) ÷ 2 ) )) ”
).

Definition prison_conflicts_safety_wit_3_split_goal_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (low < high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ ((low + ((high - low ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition prison_conflicts_safety_wit_3_split_goal_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (low < high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ ((INT_MIN) <= (low + ((high - low ) ÷ 2 ) )) ”
.

Definition prison_conflicts_safety_wit_4 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (low < high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ (((high - low ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition prison_conflicts_safety_wit_5 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (low < high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ ((high - low ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (high - low )) ”
.

Definition prison_conflicts_safety_wit_6 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (low < high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prison_conflicts_safety_wit_7 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH4 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH5 : (low < high)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (0 <= low)) (PreH11 : (low <= high)) (PreH12 : (high <= 1000000000)) (PreH13 : (PrisonFeasible ll rr ww n high )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
  **  ((( &( "feasible" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (low + ((high - low ) ÷ 2 ) ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prison_conflicts_safety_wit_8 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH5 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH6 : (low < high)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 100000)) (PreH11 : (0 <= low)) (PreH12 : (low <= high)) (PreH13 : (high <= 1000000000)) (PreH14 : (PrisonFeasible ll rr ww n high )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
  **  ((( &( "feasible" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (low + ((high - low ) ÷ 2 ) ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (((low + ((high - low ) ÷ 2 ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((low + ((high - low ) ÷ 2 ) ) + 1 )) ”
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH5 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH6 : (low < high)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 100000)) (PreH11 : (0 <= low)) (PreH12 : (low <= high)) (PreH13 : (high <= 1000000000)) (PreH14 : (PrisonFeasible ll rr ww n high )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
  **  ((( &( "feasible" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (low + ((high - low ) ÷ 2 ) ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (((low + ((high - low ) ÷ 2 ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((low + ((high - low ) ÷ 2 ) ) + 1 )) ”
).

Definition prison_conflicts_safety_wit_8_split_goal_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH5 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH6 : (low < high)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 100000)) (PreH11 : (0 <= low)) (PreH12 : (low <= high)) (PreH13 : (high <= 1000000000)) (PreH14 : (PrisonFeasible ll rr ww n high )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
  **  ((( &( "feasible" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (low + ((high - low ) ÷ 2 ) ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (((low + ((high - low ) ÷ 2 ) ) + 1 ) <= INT_MAX) ”
.

Definition prison_conflicts_safety_wit_8_split_goal_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH5 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH6 : (low < high)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 100000)) (PreH11 : (0 <= low)) (PreH12 : (low <= high)) (PreH13 : (high <= 1000000000)) (PreH14 : (PrisonFeasible ll rr ww n high )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
  **  ((( &( "feasible" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (low + ((high - low ) ÷ 2 ) ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ ((INT_MIN) <= ((low + ((high - low ) ÷ 2 ) ) + 1 )) ”
.

Definition prison_conflicts_safety_wit_9 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH5 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH6 : (low < high)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 100000)) (PreH11 : (0 <= low)) (PreH12 : (low <= high)) (PreH13 : (high <= 1000000000)) (PreH14 : (PrisonFeasible ll rr ww n high )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
  **  ((( &( "feasible" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (low + ((high - low ) ÷ 2 ) ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prison_conflicts_entail_wit_1 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (oldp: (@list Z)) (olds: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH6 : forall (i : Z), forall (j : Z), ((((0 <= i) /\ (i < j)) /\ (j < m)) -> ((((@Znth Z) (i) (ll) (0)) <> ((@Znth Z) (j) (ll) (0))) \/ (((@Znth Z) (i) (rr) (0)) <> ((@Znth Z) (j) (rr) (0)))))),
  ((( &( "high" ) )) # Int  |-> 1000000000)
  **  ((( &( "low" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) oldp )
  **  (IntArray.full size (2 * n ) olds )
|--
  EX (pl: (@list Z))  (sl: (@list Z))  (low: Z)  (high: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high <= 1000000000) ”
  &&  “ (PrisonFeasible ll rr ww n high ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t ))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (oldp: (@list Z)) (olds: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (olds)) = (2 * n ))) (PreH2 : (((@Zlength Z) (oldp)) = (2 * n ))) (PreH3 : (((@Zlength Z) (ww)) = m)) (PreH4 : (((@Zlength Z) (rr)) = m)) (PreH5 : (((@Zlength Z) (ll)) = m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH11 : forall (i : Z), forall (j : Z), ((((0 <= i) /\ (i < j)) /\ (j < m)) -> ((((@Znth Z) (i) (ll) (0)) <> ((@Znth Z) (j) (ll) (0))) \/ (((@Znth Z) (i) (rr) (0)) <> ((@Znth Z) (j) (rr) (0)))))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < 0)) -> ~((PrisonFeasible ll rr ww n t ))) ”
  &&  “ (PrisonFeasible ll rr ww n 1000000000 ) ”
  &&  emp
).

Definition prison_conflicts_entail_wit_1_split_goal_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (oldp: (@list Z)) (olds: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (olds)) = (2 * n ))) (PreH2 : (((@Zlength Z) (oldp)) = (2 * n ))) (PreH3 : (((@Zlength Z) (ww)) = m)) (PreH4 : (((@Zlength Z) (rr)) = m)) (PreH5 : (((@Zlength Z) (ll)) = m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH11 : forall (i : Z), forall (j : Z), ((((0 <= i) /\ (i < j)) /\ (j < m)) -> ((((@Znth Z) (i) (ll) (0)) <> ((@Znth Z) (j) (ll) (0))) \/ (((@Znth Z) (i) (rr) (0)) <> ((@Znth Z) (j) (rr) (0)))))),
  forall (t : Z), (((0 <= t) /\ (t < 0)) -> ~((PrisonFeasible ll rr ww n t )))
.

Definition prison_conflicts_entail_wit_1_split_goal_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (oldp: (@list Z)) (olds: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (olds)) = (2 * n ))) (PreH2 : (((@Zlength Z) (oldp)) = (2 * n ))) (PreH3 : (((@Zlength Z) (ww)) = m)) (PreH4 : (((@Zlength Z) (rr)) = m)) (PreH5 : (((@Zlength Z) (ll)) = m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))) (PreH11 : forall (i : Z), forall (j : Z), ((((0 <= i) /\ (i < j)) /\ (j < m)) -> ((((@Znth Z) (i) (ll) (0)) <> ((@Znth Z) (j) (ll) (0))) \/ (((@Znth Z) (i) (rr) (0)) <> ((@Znth Z) (j) (rr) (0)))))),
  (PrisonFeasible ll rr ww n 1000000000 )
.

Definition prison_conflicts_entail_wit_2_1 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH5 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH6 : (low < high)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 100000)) (PreH11 : (0 <= low)) (PreH12 : (low <= high)) (PreH13 : (high <= 1000000000)) (PreH14 : (PrisonFeasible ll rr ww n high )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> (low + ((high - low ) ÷ 2 ) ))
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z))  (low_2: Z)  (high_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= low_2) ”
  &&  “ (low_2 <= high_2) ”
  &&  “ (high_2 <= 1000000000) ”
  &&  “ (PrisonFeasible ll rr ww n high_2 ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < low_2)) -> ~((PrisonFeasible ll rr ww n t ))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low_2)
  **  ((( &( "high" ) )) # Int  |-> high_2)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl_2 )
  **  (IntArray.full size (2 * n ) sl_2 )
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (((@Zlength Z) (sl)) = (2 * n ))) (PreH2 : (((@Zlength Z) (pl)) = (2 * n ))) (PreH3 : (((@Zlength Z) (ww)) = m)) (PreH4 : (((@Zlength Z) (rr)) = m)) (PreH5 : (((@Zlength Z) (ll)) = m)) (PreH6 : (retval <> 0)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH10 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH11 : (low < high)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (0 <= low)) (PreH17 : (low <= high)) (PreH18 : (high <= 1000000000)) (PreH19 : (PrisonFeasible ll rr ww n high )) (PreH20 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  TT && emp 
|--
  “ ((low + ((high - low ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ (low <= (low + ((high - low ) ÷ 2 ) )) ”
  &&  emp
).

Definition prison_conflicts_entail_wit_2_1_split_goal_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (((@Zlength Z) (sl)) = (2 * n ))) (PreH2 : (((@Zlength Z) (pl)) = (2 * n ))) (PreH3 : (((@Zlength Z) (ww)) = m)) (PreH4 : (((@Zlength Z) (rr)) = m)) (PreH5 : (((@Zlength Z) (ll)) = m)) (PreH6 : (retval <> 0)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH10 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH11 : (low < high)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (0 <= low)) (PreH17 : (low <= high)) (PreH18 : (high <= 1000000000)) (PreH19 : (PrisonFeasible ll rr ww n high )) (PreH20 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((low + ((high - low ) ÷ 2 ) ) <= 1000000000)
.

Definition prison_conflicts_entail_wit_2_1_split_goal_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (((@Zlength Z) (sl)) = (2 * n ))) (PreH2 : (((@Zlength Z) (pl)) = (2 * n ))) (PreH3 : (((@Zlength Z) (ww)) = m)) (PreH4 : (((@Zlength Z) (rr)) = m)) (PreH5 : (((@Zlength Z) (ll)) = m)) (PreH6 : (retval <> 0)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH10 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH11 : (low < high)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (0 <= low)) (PreH17 : (low <= high)) (PreH18 : (high <= 1000000000)) (PreH19 : (PrisonFeasible ll rr ww n high )) (PreH20 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (low <= (low + ((high - low ) ÷ 2 ) ))
.

Definition prison_conflicts_entail_wit_2_2 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH5 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH6 : (low < high)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20000)) (PreH9 : (0 <= m)) (PreH10 : (m <= 100000)) (PreH11 : (0 <= low)) (PreH12 : (low <= high)) (PreH13 : (high <= 1000000000)) (PreH14 : (PrisonFeasible ll rr ww n high )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> ((low + ((high - low ) ÷ 2 ) ) + 1 ))
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z))  (low_2: Z)  (high_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= low_2) ”
  &&  “ (low_2 <= high_2) ”
  &&  “ (high_2 <= 1000000000) ”
  &&  “ (PrisonFeasible ll rr ww n high_2 ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < low_2)) -> ~((PrisonFeasible ll rr ww n t ))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low_2)
  **  ((( &( "high" ) )) # Int  |-> high_2)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl_2 )
  **  (IntArray.full size (2 * n ) sl_2 )
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (((@Zlength Z) (sl)) = (2 * n ))) (PreH2 : (((@Zlength Z) (pl)) = (2 * n ))) (PreH3 : (((@Zlength Z) (ww)) = m)) (PreH4 : (((@Zlength Z) (rr)) = m)) (PreH5 : (((@Zlength Z) (ll)) = m)) (PreH6 : (retval = 0)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH10 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH11 : (low < high)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (0 <= low)) (PreH17 : (low <= high)) (PreH18 : (high <= 1000000000)) (PreH19 : (PrisonFeasible ll rr ww n high )) (PreH20 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < ((low + ((high - low ) ÷ 2 ) ) + 1 ))) -> ~((PrisonFeasible ll rr ww n t ))) ”
  &&  “ (((low + ((high - low ) ÷ 2 ) ) + 1 ) <= high) ”
  &&  “ (0 <= ((low + ((high - low ) ÷ 2 ) ) + 1 )) ”
  &&  emp
).

Definition prison_conflicts_entail_wit_2_2_split_goal_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (((@Zlength Z) (sl)) = (2 * n ))) (PreH2 : (((@Zlength Z) (pl)) = (2 * n ))) (PreH3 : (((@Zlength Z) (ww)) = m)) (PreH4 : (((@Zlength Z) (rr)) = m)) (PreH5 : (((@Zlength Z) (ll)) = m)) (PreH6 : (retval = 0)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH10 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH11 : (low < high)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (0 <= low)) (PreH17 : (low <= high)) (PreH18 : (high <= 1000000000)) (PreH19 : (PrisonFeasible ll rr ww n high )) (PreH20 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  forall (t : Z), (((0 <= t) /\ (t < ((low + ((high - low ) ÷ 2 ) ) + 1 ))) -> ~((PrisonFeasible ll rr ww n t )))
.

Definition prison_conflicts_entail_wit_2_2_split_goal_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (((@Zlength Z) (sl)) = (2 * n ))) (PreH2 : (((@Zlength Z) (pl)) = (2 * n ))) (PreH3 : (((@Zlength Z) (ww)) = m)) (PreH4 : (((@Zlength Z) (rr)) = m)) (PreH5 : (((@Zlength Z) (ll)) = m)) (PreH6 : (retval = 0)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH10 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH11 : (low < high)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (0 <= low)) (PreH17 : (low <= high)) (PreH18 : (high <= 1000000000)) (PreH19 : (PrisonFeasible ll rr ww n high )) (PreH20 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (((low + ((high - low ) ÷ 2 ) ) + 1 ) <= high)
.

Definition prison_conflicts_entail_wit_2_2_split_goal_3 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (low: Z) (high: Z) (retval: Z) (pl: (@list Z)) (sl: (@list Z))  (PreH1 : (((@Zlength Z) (sl)) = (2 * n ))) (PreH2 : (((@Zlength Z) (pl)) = (2 * n ))) (PreH3 : (((@Zlength Z) (ww)) = m)) (PreH4 : (((@Zlength Z) (rr)) = m)) (PreH5 : (((@Zlength Z) (ll)) = m)) (PreH6 : (retval = 0)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval = 1) -> (PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) ))) (PreH10 : ((retval = 0) -> ~((PrisonFeasible ll rr ww n (low + ((high - low ) ÷ 2 ) ) )))) (PreH11 : (low < high)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (0 <= low)) (PreH17 : (low <= high)) (PreH18 : (high <= 1000000000)) (PreH19 : (PrisonFeasible ll rr ww n high )) (PreH20 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (0 <= ((low + ((high - low ) ÷ 2 ) ) + 1 ))
.

Definition prison_conflicts_return_wit_1 :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (low >= high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  EX (pl_2: (@list Z))  (sl_2: (@list Z)) ,
  “ (PrisonOptimum ll rr ww n low ) ”
  &&  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl_2 )
  **  (IntArray.full size (2 * n ) sl_2 )
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (low: Z) (high: Z)  (PreH1 : (low >= high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  TT && emp 
|--
  “ (PrisonOptimum ll rr ww n low ) ”
  &&  emp
).

Definition prison_conflicts_return_wit_1_split_goal_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (n: Z) (m: Z) (low: Z) (high: Z)  (PreH1 : (low >= high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (PrisonOptimum ll rr ww n low )
.

Definition prison_conflicts_partial_solve_wit_1_pure :=
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (low < high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "feasible" ) )) # Int  |->_)
  **  ((( &( "middle" ) )) # Int  |-> (low + ((high - low ) ÷ 2 ) ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ ((low + ((high - low ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ (0 <= (low + ((high - low ) ÷ 2 ) )) ”
) \/
(
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (high <= INT_MAX)) (PreH2 : (low <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low + ((high - low ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (high >= INT_MIN)) (PreH7 : (low >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((low + ((high - low ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (low < high)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (0 <= low)) (PreH17 : (low <= high)) (PreH18 : (high <= 1000000000)) (PreH19 : (PrisonFeasible ll rr ww n high )) (PreH20 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "feasible" ) )) # Int  |->_)
  **  ((( &( "middle" ) )) # Int  |-> (low + ((high - low ) ÷ 2 ) ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ (0 <= (low + ((high - low ) ÷ 2 ) )) ”
  &&  “ ((low + ((high - low ) ÷ 2 ) ) <= 1000000000) ”
).

Definition prison_conflicts_partial_solve_wit_1_pure_split_goal_1 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (high <= INT_MAX)) (PreH2 : (low <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low + ((high - low ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (high >= INT_MIN)) (PreH7 : (low >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((low + ((high - low ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (low < high)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (0 <= low)) (PreH17 : (low <= high)) (PreH18 : (high <= 1000000000)) (PreH19 : (PrisonFeasible ll rr ww n high )) (PreH20 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "feasible" ) )) # Int  |->_)
  **  ((( &( "middle" ) )) # Int  |-> (low + ((high - low ) ÷ 2 ) ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ (0 <= (low + ((high - low ) ÷ 2 ) )) ”
.

Definition prison_conflicts_partial_solve_wit_1_pure_split_goal_2 :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (high <= INT_MAX)) (PreH2 : (low <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low + ((high - low ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (high >= INT_MIN)) (PreH7 : (low >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((low + ((high - low ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (low < high)) (PreH12 : (1 <= n)) (PreH13 : (n <= 20000)) (PreH14 : (0 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (0 <= low)) (PreH17 : (low <= high)) (PreH18 : (high <= 1000000000)) (PreH19 : (PrisonFeasible ll rr ww n high )) (PreH20 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  ((( &( "feasible" ) )) # Int  |->_)
  **  ((( &( "middle" ) )) # Int  |-> (low + ((high - low ) ÷ 2 ) ))
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "parent" ) )) # Ptr  |-> parent)
  **  ((( &( "size" ) )) # Ptr  |-> size)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ ((low + ((high - low ) ÷ 2 ) ) <= 1000000000) ”
.

Definition prison_conflicts_partial_solve_wit_1_aux :=
forall (ll: (@list Z)) (rr: (@list Z)) (ww: (@list Z)) (left: Z) (right: Z) (weight: Z) (n: Z) (m: Z) (parent: Z) (size: Z) (pl: (@list Z)) (sl: (@list Z)) (low: Z) (high: Z)  (PreH1 : (low < high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high <= 1000000000)) (PreH9 : (PrisonFeasible ll rr ww n high )) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t )))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000)))),
  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
|--
  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= (low + ((high - low ) ÷ 2 ) )) ”
  &&  “ ((low + ((high - low ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  “ (low < high) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high <= 1000000000) ”
  &&  “ (PrisonFeasible ll rr ww n high ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < low)) -> ~((PrisonFeasible ll rr ww n t ))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((((0 <= ((@Znth Z) (i) (ll) (0))) /\ (((@Znth Z) (i) (ll) (0)) < ((@Znth Z) (i) (rr) (0)))) /\ (((@Znth Z) (i) (rr) (0)) < n)) /\ (1 <= ((@Znth Z) (i) (ww) (0)))) /\ (((@Znth Z) (i) (ww) (0)) <= 1000000000))) ”
  &&  (IntArray.full left m ll )
  **  (IntArray.full right m rr )
  **  (IntArray.full weight m ww )
  **  (IntArray.full parent (2 * n ) pl )
  **  (IntArray.full size (2 * n ) sl )
.

Definition prison_conflicts_partial_solve_wit_1 := prison_conflicts_partial_solve_wit_1_pure -> prison_conflicts_partial_solve_wit_1_aux.

Module Type VC_Correct.


Axiom proof_of_dsu_initialize_safety_wit_1 : dsu_initialize_safety_wit_1.
Axiom proof_of_dsu_initialize_safety_wit_2 : dsu_initialize_safety_wit_2.
Axiom proof_of_dsu_initialize_safety_wit_3 : dsu_initialize_safety_wit_3.
Axiom proof_of_dsu_initialize_safety_wit_4 : dsu_initialize_safety_wit_4.
Axiom proof_of_dsu_initialize_entail_wit_1 : dsu_initialize_entail_wit_1.
Axiom proof_of_dsu_initialize_entail_wit_2 : dsu_initialize_entail_wit_2.
Axiom proof_of_dsu_initialize_return_wit_1 : dsu_initialize_return_wit_1.
Axiom proof_of_dsu_initialize_partial_solve_wit_1 : dsu_initialize_partial_solve_wit_1.
Axiom proof_of_dsu_initialize_partial_solve_wit_2 : dsu_initialize_partial_solve_wit_2.
Axiom proof_of_dsu_find_entail_wit_1 : dsu_find_entail_wit_1.
Axiom proof_of_dsu_find_entail_wit_2 : dsu_find_entail_wit_2.
Axiom proof_of_dsu_find_return_wit_1 : dsu_find_return_wit_1.
Axiom proof_of_dsu_find_partial_solve_wit_1 : dsu_find_partial_solve_wit_1.
Axiom proof_of_dsu_find_partial_solve_wit_2 : dsu_find_partial_solve_wit_2.
Axiom proof_of_dsu_unite_safety_wit_1 : dsu_unite_safety_wit_1.
Axiom proof_of_dsu_unite_safety_wit_2 : dsu_unite_safety_wit_2.
Axiom proof_of_dsu_unite_return_wit_1 : dsu_unite_return_wit_1.
Axiom proof_of_dsu_unite_return_wit_2 : dsu_unite_return_wit_2.
Axiom proof_of_dsu_unite_return_wit_3 : dsu_unite_return_wit_3.
Axiom proof_of_dsu_unite_partial_solve_wit_1_pure : dsu_unite_partial_solve_wit_1_pure.
Axiom proof_of_dsu_unite_partial_solve_wit_1 : dsu_unite_partial_solve_wit_1.
Axiom proof_of_dsu_unite_partial_solve_wit_2_pure : dsu_unite_partial_solve_wit_2_pure.
Axiom proof_of_dsu_unite_partial_solve_wit_2 : dsu_unite_partial_solve_wit_2.
Axiom proof_of_dsu_unite_partial_solve_wit_3 : dsu_unite_partial_solve_wit_3.
Axiom proof_of_dsu_unite_partial_solve_wit_4 : dsu_unite_partial_solve_wit_4.
Axiom proof_of_dsu_unite_partial_solve_wit_5 : dsu_unite_partial_solve_wit_5.
Axiom proof_of_dsu_unite_partial_solve_wit_6 : dsu_unite_partial_solve_wit_6.
Axiom proof_of_dsu_unite_partial_solve_wit_7 : dsu_unite_partial_solve_wit_7.
Axiom proof_of_dsu_unite_partial_solve_wit_8 : dsu_unite_partial_solve_wit_8.
Axiom proof_of_prison_feasible_safety_wit_1 : prison_feasible_safety_wit_1.
Axiom proof_of_prison_feasible_safety_wit_2 : prison_feasible_safety_wit_2.
Axiom proof_of_prison_feasible_safety_wit_3 : prison_feasible_safety_wit_3.
Axiom proof_of_prison_feasible_safety_wit_4 : prison_feasible_safety_wit_4.
Axiom proof_of_prison_feasible_safety_wit_5 : prison_feasible_safety_wit_5.
Axiom proof_of_prison_feasible_safety_wit_6 : prison_feasible_safety_wit_6.
Axiom proof_of_prison_feasible_safety_wit_7 : prison_feasible_safety_wit_7.
Axiom proof_of_prison_feasible_safety_wit_8 : prison_feasible_safety_wit_8.
Axiom proof_of_prison_feasible_safety_wit_9 : prison_feasible_safety_wit_9.
Axiom proof_of_prison_feasible_safety_wit_10 : prison_feasible_safety_wit_10.
Axiom proof_of_prison_feasible_safety_wit_11 : prison_feasible_safety_wit_11.
Axiom proof_of_prison_feasible_entail_wit_1 : prison_feasible_entail_wit_1.
Axiom proof_of_prison_feasible_entail_wit_2_1 : prison_feasible_entail_wit_2_1.
Axiom proof_of_prison_feasible_entail_wit_2_2 : prison_feasible_entail_wit_2_2.
Axiom proof_of_prison_feasible_return_wit_1 : prison_feasible_return_wit_1.
Axiom proof_of_prison_feasible_return_wit_2 : prison_feasible_return_wit_2.
Axiom proof_of_prison_feasible_partial_solve_wit_1 : prison_feasible_partial_solve_wit_1.
Axiom proof_of_prison_feasible_partial_solve_wit_2 : prison_feasible_partial_solve_wit_2.
Axiom proof_of_prison_feasible_partial_solve_wit_3 : prison_feasible_partial_solve_wit_3.
Axiom proof_of_prison_feasible_partial_solve_wit_4 : prison_feasible_partial_solve_wit_4.
Axiom proof_of_prison_feasible_partial_solve_wit_5_pure : prison_feasible_partial_solve_wit_5_pure.
Axiom proof_of_prison_feasible_partial_solve_wit_5 : prison_feasible_partial_solve_wit_5.
Axiom proof_of_prison_feasible_partial_solve_wit_6_pure : prison_feasible_partial_solve_wit_6_pure.
Axiom proof_of_prison_feasible_partial_solve_wit_6 : prison_feasible_partial_solve_wit_6.
Axiom proof_of_prison_feasible_partial_solve_wit_7_pure : prison_feasible_partial_solve_wit_7_pure.
Axiom proof_of_prison_feasible_partial_solve_wit_7 : prison_feasible_partial_solve_wit_7.
Axiom proof_of_prison_feasible_partial_solve_wit_8_pure : prison_feasible_partial_solve_wit_8_pure.
Axiom proof_of_prison_feasible_partial_solve_wit_8 : prison_feasible_partial_solve_wit_8.
Axiom proof_of_prison_conflicts_safety_wit_1 : prison_conflicts_safety_wit_1.
Axiom proof_of_prison_conflicts_safety_wit_2 : prison_conflicts_safety_wit_2.
Axiom proof_of_prison_conflicts_safety_wit_3 : prison_conflicts_safety_wit_3.
Axiom proof_of_prison_conflicts_safety_wit_4 : prison_conflicts_safety_wit_4.
Axiom proof_of_prison_conflicts_safety_wit_5 : prison_conflicts_safety_wit_5.
Axiom proof_of_prison_conflicts_safety_wit_6 : prison_conflicts_safety_wit_6.
Axiom proof_of_prison_conflicts_safety_wit_7 : prison_conflicts_safety_wit_7.
Axiom proof_of_prison_conflicts_safety_wit_8 : prison_conflicts_safety_wit_8.
Axiom proof_of_prison_conflicts_safety_wit_9 : prison_conflicts_safety_wit_9.
Axiom proof_of_prison_conflicts_entail_wit_1 : prison_conflicts_entail_wit_1.
Axiom proof_of_prison_conflicts_entail_wit_2_1 : prison_conflicts_entail_wit_2_1.
Axiom proof_of_prison_conflicts_entail_wit_2_2 : prison_conflicts_entail_wit_2_2.
Axiom proof_of_prison_conflicts_return_wit_1 : prison_conflicts_return_wit_1.
Axiom proof_of_prison_conflicts_partial_solve_wit_1_pure : prison_conflicts_partial_solve_wit_1_pure.
Axiom proof_of_prison_conflicts_partial_solve_wit_1 : prison_conflicts_partial_solve_wit_1.

End VC_Correct.
