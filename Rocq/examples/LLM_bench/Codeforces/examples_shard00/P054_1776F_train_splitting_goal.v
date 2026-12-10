From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (e: (@list (Z * Z))),
ALL (u_data: (@list Z)),
ALL (v_data: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as u), ((_ as v), (_ as colors))))) =>
  (“ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength (Z * Z)) (e)) <= 1225) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (e)))) -> (((0 <= ((@fst Z Z) ((Znth i e inhabitant)))) /\ (((@fst Z Z) ((Znth i e inhabitant))) < n)) /\ ((0 <= ((@snd Z Z) ((Znth i e inhabitant)))) /\ (((@snd Z Z) ((Znth i e inhabitant))) < n)))) ”
  &&  “ (Pre n e ) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i u_data 0) = ((@fst Z Z) ((Znth i e inhabitant)))) /\ ((Znth i v_data 0) = ((@snd Z Z) ((Znth i e inhabitant)))))) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )))
  (fun '((_ as n), ((_ as m), ((_ as u), ((_ as v), (_ as colors))))) retval =>
  (EX (color_count: Z)  (result: (@list Z)) ,
  “ (Spec n e ((@pair Z (@list Z)) (color_count) (result)) ) ”
  &&  “ (retval = color_count) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result )))
  F.
End solver.
Module free.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module calloc.
Definition calloc_int : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= cap) ”
  &&  “ (nmemb = cap) ”
  &&  “ (size = sizeof(INT)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.full retval cap ((@repeat_Z Z) (0) (cap)) )))
  F.
End calloc.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module free.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End free.
Module calloc.
Definition calloc_int : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int.
End calloc.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1 ) <= ((@Zlength (Z * Z)) (e)))) (PreH5 : (((@Zlength (Z * Z)) (e)) <= 1225)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (e)))) -> (((0 <= ((@fst Z Z) ((Znth i e inhabitant)))) /\ (((@fst Z Z) ((Znth i e inhabitant))) < n)) /\ ((0 <= ((@snd Z Z) ((Znth i e inhabitant)))) /\ (((@snd Z Z) ((Znth i e inhabitant))) < n))))) (PreH7 : (Pre n e )) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i u_data 0) = ((@fst Z Z) ((Znth i e inhabitant)))) /\ ((Znth i v_data 0) = ((@snd Z Z) ((Znth i e inhabitant))))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full retval n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "deg" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n degrees )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  “ (((Znth (Znth i u_data 0) degrees 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i u_data 0) degrees 0) + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n degrees )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full colors m )
|--
  “ (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) ”
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full colors m )
|--
  “ (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) ”
).

Definition solver_safety_wit_4_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full colors m )
|--
  “ (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_4_split_goal_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full colors m )
|--
  “ ((INT_MIN) <= ((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full colors m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n ((@replace_Znth Z) ((Znth i v_data 0)) (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) (((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)))) )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full colors m )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n ((@replace_Znth Z) ((Znth i v_data 0)) (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) (((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)))) )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full colors m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  ((( &( "pivot" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_9 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  ((( &( "pivot" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |-> (-1))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (deg <> 0)) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1 ) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH12 : (Pre n e )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotPrefix n degrees i )) (PreH17 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  (IntArray.full deg n degrees )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (deg <> 0)) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1 ) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH12 : (Pre n e )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotPrefix n degrees i )) (PreH17 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  (IntArray.full deg n degrees )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i degrees 0) >= (n - 1 ))) (PreH2 : (i < n)) (PreH3 : (deg <> 0)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotPrefix n degrees i )) (PreH18 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  (IntArray.full deg n degrees )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i degrees 0) >= (n - 1 ))) (PreH2 : (i < n)) (PreH3 : (deg <> 0)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotPrefix n degrees i )) (PreH18 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  (IntArray.full deg n degrees )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (deg <> 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1 ) <= m)) (PreH5 : (m <= 1225)) (PreH6 : (m = ((@Zlength (Z * Z)) (e)))) (PreH7 : (((@Zlength Z) (u_data)) = m)) (PreH8 : (((@Zlength Z) (v_data)) = m)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH10 : (Pre n e )) (PreH11 : (DegreePrefix n e m degrees )) (PreH12 : (PivotChoice n degrees pivot )),
  ((( &( "kinds" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot >= 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  ((( &( "kinds" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_17 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot >= 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "kinds" ) )) # Int  |-> 2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_18 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) = pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 2)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels )),
  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_21 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) = pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full deg n degrees )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_22 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) = pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_23 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 2)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full v m v_data )
  **  (IntArray.full deg n degrees )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 2)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full v m v_data )
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full deg n degrees )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_26 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_27 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot < 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  ((( &( "kinds" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_28 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot < 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "kinds" ) )) # Int  |-> 3)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot < 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> 1)
  **  ((( &( "kinds" ) )) # Int  |-> 3)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_30 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_31 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 0)) (PreH19 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_32 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) <> 0)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 3)) (PreH5 : (pivot = (-1))) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Z * Z)) (e)))) (PreH11 : (((@Zlength Z) (u_data)) = m)) (PreH12 : (((@Zlength Z) (v_data)) = m)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH14 : (Pre n e )) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotChoice n degrees pivot )) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (first = 0)) (PreH20 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_33 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) <> 0)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 3)) (PreH5 : (pivot = (-1))) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Z * Z)) (e)))) (PreH11 : (((@Zlength Z) (u_data)) = m)) (PreH12 : (((@Zlength Z) (v_data)) = m)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH14 : (Pre n e )) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotChoice n degrees pivot )) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (first = 1)) (PreH20 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_34 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ False ”
.

Definition solver_safety_wit_35 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_36 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ False ”
.

Definition solver_safety_wit_38 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_39 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ False ”
.

Definition solver_safety_wit_40 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 0)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ False ”
.

Definition solver_safety_wit_41 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 0)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_42 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full v m v_data )
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_43 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full v m v_data )
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_44 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_45 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 0)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full deg n degrees )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_46 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_47 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_48 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> 0)
  **  (IntArray.full v m v_data )
  **  (IntArray.full deg n degrees )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_49 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> 0)
  **  (IntArray.full v m v_data )
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_50 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> 0)
  **  (IntArray.full v m v_data )
  **  (IntArray.full deg n degrees )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_51 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> 0)
  **  (IntArray.full v m v_data )
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_52 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> 0)
  **  (IntArray.full deg n degrees )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_53 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> 0)
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_54 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 0)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> 0)
  **  (IntArray.full deg n degrees )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_55 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 0)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> 0)
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_56 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (3) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full deg n degrees )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_57 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (3) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_58 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (3) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full deg n degrees )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_59 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (3) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "colors" ) )) # Ptr  |-> colors)
  **  ((( &( "deg" ) )) # Ptr  |-> deg)
  **  ((( &( "kinds" ) )) # Int  |-> kinds)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray.full deg n degrees )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1 ) <= ((@Zlength (Z * Z)) (e)))) (PreH5 : (((@Zlength (Z * Z)) (e)) <= 1225)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (e)))) -> (((0 <= ((@fst Z Z) ((Znth i e inhabitant)))) /\ (((@fst Z Z) ((Znth i e inhabitant))) < n)) /\ ((0 <= ((@snd Z Z) ((Znth i e inhabitant)))) /\ (((@snd Z Z) ((Znth i e inhabitant))) < n))))) (PreH7 : (Pre n e )) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i u_data 0) = ((@fst Z Z) ((Znth i e inhabitant)))) /\ ((Znth i v_data 0) = ((@snd Z Z) ((Znth i e inhabitant))))))),
  (IntArray.full retval n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  EX (degrees: (@list Z)) ,
  “ (retval <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (DegreePrefix n e 0 degrees ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * 0 )))) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full retval n degrees )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1 ) <= ((@Zlength (Z * Z)) (e)))) (PreH5 : (((@Zlength (Z * Z)) (e)) <= 1225)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (e)))) -> (((0 <= ((@fst Z Z) ((Znth i e inhabitant)))) /\ (((@fst Z Z) ((Znth i e inhabitant))) < n)) /\ ((0 <= ((@snd Z Z) ((Znth i e inhabitant)))) /\ (((@snd Z Z) ((Znth i e inhabitant))) < n))))) (PreH7 : (Pre n e )) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i u_data 0) = ((@fst Z Z) ((Znth i e inhabitant)))) /\ ((Znth i v_data 0) = ((@snd Z Z) ((Znth i e inhabitant))))))),
  TT && emp 
|--
  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x ((@repeat_Z Z) (0) (n)) 0)) /\ ((Znth x ((@repeat_Z Z) (0) (n)) 0) <= (2 * 0 )))) ”
  &&  “ (DegreePrefix n e 0 ((@repeat_Z Z) (0) (n)) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1 ) <= ((@Zlength (Z * Z)) (e)))) (PreH5 : (((@Zlength (Z * Z)) (e)) <= 1225)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (e)))) -> (((0 <= ((@fst Z Z) ((Znth i e inhabitant)))) /\ (((@fst Z Z) ((Znth i e inhabitant))) < n)) /\ ((0 <= ((@snd Z Z) ((Znth i e inhabitant)))) /\ (((@snd Z Z) ((Znth i e inhabitant))) < n))))) (PreH7 : (Pre n e )) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i u_data 0) = ((@fst Z Z) ((Znth i e inhabitant)))) /\ ((Znth i v_data 0) = ((@snd Z Z) ((Znth i e inhabitant))))))),
  forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x ((@repeat_Z Z) (0) (n)) 0)) /\ ((Znth x ((@repeat_Z Z) (0) (n)) 0) <= (2 * 0 ))))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1 ) <= ((@Zlength (Z * Z)) (e)))) (PreH5 : (((@Zlength (Z * Z)) (e)) <= 1225)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (e)))) -> (((0 <= ((@fst Z Z) ((Znth i e inhabitant)))) /\ (((@fst Z Z) ((Znth i e inhabitant))) < n)) /\ ((0 <= ((@snd Z Z) ((Znth i e inhabitant)))) /\ (((@snd Z Z) ((Znth i e inhabitant))) < n))))) (PreH7 : (Pre n e )) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i u_data 0) = ((@fst Z Z) ((Znth i e inhabitant)))) /\ ((Znth i v_data 0) = ((@snd Z Z) ((Znth i e inhabitant))))))),
  (DegreePrefix n e 0 ((@repeat_Z Z) (0) (n)) )
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : ((n - 1 ) <= ((@Zlength (Z * Z)) (e)))) (PreH5 : (((@Zlength (Z * Z)) (e)) <= 1225)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (e)))) -> (((0 <= ((@fst Z Z) ((Znth i e inhabitant)))) /\ (((@fst Z Z) ((Znth i e inhabitant))) < n)) /\ ((0 <= ((@snd Z Z) ((Znth i e inhabitant)))) /\ (((@snd Z Z) ((Znth i e inhabitant))) < n))))) (PreH7 : (Pre n e )) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i u_data 0) = ((@fst Z Z) ((Znth i e inhabitant)))) /\ ((Znth i v_data 0) = ((@snd Z Z) ((Znth i e inhabitant))))))),
  forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))
.

Definition solver_entail_wit_2 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n ((@replace_Znth Z) ((Znth i v_data 0)) (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) (((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)))) )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.undef_full colors m )
|--
  EX (degrees_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (DegreePrefix n e (i + 1 ) degrees_2 ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees_2 0)) /\ ((Znth x degrees_2 0) <= (2 * (i + 1 ) )))) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  TT && emp 
|--
  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x ((@replace_Znth Z) ((Znth i v_data 0)) (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) (((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)))) 0)) /\ ((Znth x ((@replace_Znth Z) ((Znth i v_data 0)) (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) (((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)))) 0) <= (2 * (i + 1 ) )))) ”
  &&  “ (DegreePrefix n e (i + 1 ) ((@replace_Znth Z) ((Znth i v_data 0)) (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) (((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)))) ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x ((@replace_Znth Z) ((Znth i v_data 0)) (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) (((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)))) 0)) /\ ((Znth x ((@replace_Znth Z) ((Znth i v_data 0)) (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) (((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)))) 0) <= (2 * (i + 1 ) ))))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (DegreePrefix n e (i + 1 ) ((@replace_Znth Z) ((Znth i v_data 0)) (((Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0) + 1 )) (((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)))) )
.

Definition solver_entail_wit_3 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ ((-1) = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotPrefix n degrees_2 0 ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees_2 0)) /\ ((Znth x degrees_2 0) <= (n - 1 )))) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  TT && emp 
|--
  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 )))) ”
  &&  “ (PivotPrefix n degrees 0 ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (PivotPrefix n degrees 0 )
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (DegreePrefix n e m degrees )
.

Definition solver_entail_wit_4 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i degrees 0) >= (n - 1 ))) (PreH2 : (i < n)) (PreH3 : (deg <> 0)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotPrefix n degrees i )) (PreH18 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  (IntArray.full deg n degrees )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  EX (degrees_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotPrefix n degrees_2 (i + 1 ) ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees_2 0)) /\ ((Znth x degrees_2 0) <= (n - 1 )))) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i degrees 0) >= (n - 1 ))) (PreH2 : (i < n)) (PreH3 : (deg <> 0)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotPrefix n degrees i )) (PreH18 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  TT && emp 
|--
  “ (PivotPrefix n degrees (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i degrees 0) >= (n - 1 ))) (PreH2 : (i < n)) (PreH3 : (deg <> 0)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotPrefix n degrees i )) (PreH18 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  (PivotPrefix n degrees (i + 1 ) )
.

Definition solver_entail_wit_5_1 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (deg <> 0)) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1 ) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH12 : (Pre n e )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotPrefix n degrees i )) (PreH17 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (deg <> 0)) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1 ) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH12 : (Pre n e )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotPrefix n degrees i )) (PreH17 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  TT && emp 
|--
  “ (PivotChoice n degrees (-1) ) ”
  &&  emp
).

Definition solver_entail_wit_5_1_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (deg <> 0)) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1 ) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH12 : (Pre n e )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotPrefix n degrees i )) (PreH17 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  (PivotChoice n degrees (-1) )
.

Definition solver_entail_wit_5_2 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i degrees 0) < (n - 1 ))) (PreH2 : (i < n)) (PreH3 : (deg <> 0)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotPrefix n degrees i )) (PreH18 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  (IntArray.full deg n degrees )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  EX (degrees_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 i ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i degrees 0) < (n - 1 ))) (PreH2 : (i < n)) (PreH3 : (deg <> 0)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotPrefix n degrees i )) (PreH18 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  TT && emp 
|--
  “ (PivotChoice n degrees i ) ”
  &&  emp
).

Definition solver_entail_wit_5_2_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i degrees 0) < (n - 1 ))) (PreH2 : (i < n)) (PreH3 : (deg <> 0)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotPrefix n degrees i )) (PreH18 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  (PivotChoice n degrees i )
.

Definition solver_entail_wit_6 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot >= 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (labels: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (2 = 2) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (PivotColorPrefix e pivot 0 labels ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 0 labels )
  **  (IntArray.undef_seg colors 0 m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot >= 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  TT && emp 
|--
  “ (PivotColorPrefix e pivot 0 (@nil Z) ) ”
  &&  “ (pivot < n) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot >= 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  (PivotColorPrefix e pivot 0 (@nil Z) )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot >= 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  (pivot < n)
.

Definition solver_entail_wit_7_1 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) = pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (labels_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (kinds = 2) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (PivotColorPrefix e pivot (i + 1 ) labels_2 ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 (i + 1 ) labels_2 )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) = pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  TT && emp 
|--
  “ (PivotColorPrefix e pivot (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_7_1_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) = pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (PivotColorPrefix e pivot (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
.

Definition solver_entail_wit_7_2 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 2)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (labels_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (kinds = 2) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (PivotColorPrefix e pivot (i + 1 ) labels_2 ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 (i + 1 ) labels_2 )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 2)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels )),
  TT && emp 
|--
  “ (PivotColorPrefix e pivot (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_7_2_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 2)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels )),
  (PivotColorPrefix e pivot (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
.

Definition solver_entail_wit_7_3 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (labels_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (kinds = 2) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (PivotColorPrefix e pivot (i + 1 ) labels_2 ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 (i + 1 ) labels_2 )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  TT && emp 
|--
  “ (PivotColorPrefix e pivot (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_7_3_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (PivotColorPrefix e pivot (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
.

Definition solver_entail_wit_8 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot < 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (labels: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (3 = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (1 = 1) ”
  &&  “ (CompleteColorPrefix e 0 1 labels ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 0 labels )
  **  (IntArray.undef_seg colors 0 m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot < 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  TT && emp 
|--
  “ (CompleteColorPrefix e 0 1 (@nil Z) ) ”
  &&  “ (pivot = (-1)) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot < 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  (CompleteColorPrefix e 0 1 (@nil Z) )
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z)  `(Inhabited (Z * Z)) (PreH1 : (pivot < 0)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (DegreePrefix n e m degrees )) (PreH13 : (PivotChoice n degrees pivot )),
  (pivot = (-1))
.

Definition solver_entail_wit_9_1 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (labels_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 = 0) ”
  &&  “ (CompleteColorPrefix e (i + 1 ) 0 labels_2 ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 (i + 1 ) labels_2 )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1 ) 0 ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_9_1_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (CompleteColorPrefix e (i + 1 ) 0 ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
.

Definition solver_entail_wit_9_2 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (labels_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 = 0) ”
  &&  “ (CompleteColorPrefix e (i + 1 ) 0 labels_2 ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 (i + 1 ) labels_2 )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1 ) 0 ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_9_2_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (CompleteColorPrefix e (i + 1 ) 0 ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
.

Definition solver_entail_wit_9_3 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (labels_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 = 0) ”
  &&  “ (CompleteColorPrefix e (i + 1 ) 0 labels_2 ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 (i + 1 ) labels_2 )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels )),
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1 ) 0 ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_9_3_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (CompleteColorPrefix e (i + 1 ) 0 ((@app Z) (labels) (((@cons Z) (1) ((@nil Z))))) )
.

Definition solver_entail_wit_9_4 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 0)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (labels_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 = 0) ”
  &&  “ (CompleteColorPrefix e (i + 1 ) 0 labels_2 ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 (i + 1 ) labels_2 )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 0)) (PreH22 : (CompleteColorPrefix e i first labels )),
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1 ) 0 ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_9_4_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 0)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (CompleteColorPrefix e (i + 1 ) 0 ((@app Z) (labels) (((@cons Z) (2) ((@nil Z))))) )
.

Definition solver_entail_wit_9_5 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (3) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (labels_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (first = 1) ”
  &&  “ (CompleteColorPrefix e (i + 1 ) first labels_2 ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 (i + 1 ) labels_2 )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1 ) 1 ((@app Z) (labels) (((@cons Z) (3) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_9_5_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (CompleteColorPrefix e (i + 1 ) 1 ((@app Z) (labels) (((@cons Z) (3) ((@nil Z))))) )
.

Definition solver_entail_wit_9_6 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.seg colors 0 (i + 1 ) ((@app Z) (labels) (((@cons Z) (3) ((@nil Z))))) )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (labels_2: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees_2 ) ”
  &&  “ (PivotChoice n degrees_2 pivot ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (first = 0) ”
  &&  “ (CompleteColorPrefix e (i + 1 ) first labels_2 ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 (i + 1 ) labels_2 )
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  TT && emp 
|--
  “ (CompleteColorPrefix e (i + 1 ) 0 ((@app Z) (labels) (((@cons Z) (3) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_9_6_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (CompleteColorPrefix e (i + 1 ) 0 ((@app Z) (labels) (((@cons Z) (3) ((@nil Z))))) )
.

Definition solver_entail_wit_10_1 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 2)) (PreH4 : (0 <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Z * Z)) (e)))) (PreH11 : (((@Zlength Z) (u_data)) = m)) (PreH12 : (((@Zlength Z) (v_data)) = m)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH14 : (Pre n e )) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotChoice n degrees pivot )) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (result: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (kinds = 2) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ (Pre n e ) ”
  &&  “ (((@Zlength Z) (result)) = m) ”
  &&  “ (Spec n e ((@pair Z (@list Z)) (kinds) (result)) ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 2)) (PreH4 : (0 <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Z * Z)) (e)))) (PreH11 : (((@Zlength Z) (u_data)) = m)) (PreH12 : (((@Zlength Z) (v_data)) = m)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH14 : (Pre n e )) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotChoice n degrees pivot )) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels )),
  TT && emp 
|--
  “ (Spec n e ((@pair Z (@list Z)) (2) (labels)) ) ”
  &&  “ (((@Zlength Z) (labels)) = m) ”
  &&  emp
).

Definition solver_entail_wit_10_1_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 2)) (PreH4 : (0 <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Z * Z)) (e)))) (PreH11 : (((@Zlength Z) (u_data)) = m)) (PreH12 : (((@Zlength Z) (v_data)) = m)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH14 : (Pre n e )) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotChoice n degrees pivot )) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels )),
  (Spec n e ((@pair Z (@list Z)) (2) (labels)) )
.

Definition solver_entail_wit_10_1_split_goal_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 2)) (PreH4 : (0 <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Z * Z)) (e)))) (PreH11 : (((@Zlength Z) (u_data)) = m)) (PreH12 : (((@Zlength Z) (v_data)) = m)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH14 : (Pre n e )) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotChoice n degrees pivot )) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels )),
  (((@Zlength Z) (labels)) = m)
.

Definition solver_entail_wit_10_2 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (result: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (kinds = 3) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ (Pre n e ) ”
  &&  “ (((@Zlength Z) (result)) = m) ”
  &&  “ (Spec n e ((@pair Z (@list Z)) (kinds) (result)) ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels )),
  TT && emp 
|--
  “ (Spec n e ((@pair Z (@list Z)) (3) (labels)) ) ”
  &&  “ (((@Zlength Z) (labels)) = m) ”
  &&  emp
).

Definition solver_entail_wit_10_2_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels )),
  (Spec n e ((@pair Z (@list Z)) (3) (labels)) )
.

Definition solver_entail_wit_10_2_split_goal_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels )),
  (((@Zlength Z) (labels)) = m)
.

Definition solver_entail_wit_10_3 :=
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 0)) (PreH19 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  EX (degrees_2: (@list Z))  (result: (@list Z)) ,
  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (kinds = 3) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ (Pre n e ) ”
  &&  “ (((@Zlength Z) (result)) = m) ”
  &&  “ (Spec n e ((@pair Z (@list Z)) (kinds) (result)) ) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result )
  **  (IntArray.full deg n degrees_2 )
) \/
(
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 0)) (PreH19 : (CompleteColorPrefix e i first labels )),
  TT && emp 
|--
  “ (Spec n e ((@pair Z (@list Z)) (3) (labels)) ) ”
  &&  “ (((@Zlength Z) (labels)) = m) ”
  &&  emp
).

Definition solver_entail_wit_10_3_split_goal_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 0)) (PreH19 : (CompleteColorPrefix e i first labels )),
  (Spec n e ((@pair Z (@list Z)) (3) (labels)) )
.

Definition solver_entail_wit_10_3_split_goal_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 0)) (PreH19 : (CompleteColorPrefix e i first labels )),
  (((@Zlength Z) (labels)) = m)
.

Definition solver_return_wit_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (result: (@list Z)) (deg: Z) (pivot: Z) (kinds: Z)  (PreH1 : (deg <> 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (kinds = 2)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : (Pre n e )) (PreH11 : (((@Zlength Z) (result)) = m)) (PreH12 : (Spec n e ((@pair Z (@list Z)) (kinds) (result)) )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result )
|--
  EX (color_count: Z)  (result_2: (@list Z)) ,
  “ (Spec n e ((@pair Z (@list Z)) (color_count) (result_2)) ) ”
  &&  “ (kinds = color_count) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result_2 )
.

Definition solver_return_wit_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (result: (@list Z)) (deg: Z) (pivot: Z) (kinds: Z)  (PreH1 : (deg <> 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : (pivot = (-1))) (PreH5 : (kinds = 3)) (PreH6 : (m = ((@Zlength (Z * Z)) (e)))) (PreH7 : (((@Zlength Z) (u_data)) = m)) (PreH8 : (((@Zlength Z) (v_data)) = m)) (PreH9 : (Pre n e )) (PreH10 : (((@Zlength Z) (result)) = m)) (PreH11 : (Spec n e ((@pair Z (@list Z)) (kinds) (result)) )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result )
|--
  EX (color_count: Z)  (result_2: (@list Z)) ,
  “ (Spec n e ((@pair Z (@list Z)) (color_count) (result_2)) ) ”
  &&  “ (kinds = color_count) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result_2 )
.

Definition solver_partial_solve_wit_1 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z)  `(Inhabited (Z * Z)) (PreH1 : (3 <= n)) (PreH2 : (n <= 50)) (PreH3 : ((n - 1 ) <= ((@Zlength (Z * Z)) (e)))) (PreH4 : (((@Zlength (Z * Z)) (e)) <= 1225)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (e)))) -> (((0 <= ((@fst Z Z) ((Znth i e inhabitant)))) /\ (((@fst Z Z) ((Znth i e inhabitant))) < n)) /\ ((0 <= ((@snd Z Z) ((Znth i e inhabitant)))) /\ (((@snd Z Z) ((Znth i e inhabitant))) < n))))) (PreH6 : (Pre n e )) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i u_data 0) = ((@fst Z Z) ((Znth i e inhabitant)))) /\ ((Znth i v_data 0) = ((@snd Z Z) ((Znth i e inhabitant))))))),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  “ (0 <= n) ”
  &&  “ (n = n) ”
  &&  “ (sizeof(INT) = sizeof(INT)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength (Z * Z)) (e)) <= 1225) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (e)))) -> (((0 <= ((@fst Z Z) ((Znth i e inhabitant)))) /\ (((@fst Z Z) ((Znth i e inhabitant))) < n)) /\ ((0 <= ((@snd Z Z) ((Znth i e inhabitant)))) /\ (((@snd Z Z) ((Znth i e inhabitant))) < n)))) ”
  &&  “ (Pre n e ) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> (((Znth i u_data 0) = ((@fst Z Z) ((Znth i e inhabitant)))) /\ ((Znth i v_data 0) = ((@snd Z Z) ((Znth i e inhabitant)))))) ”
  &&  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
.

Definition solver_partial_solve_wit_2 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DegreePrefix n e i degrees ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i )))) ”
  &&  (((u + (i * sizeof(INT)))) # Int  |-> (Znth i u_data 0))
  **  (IntArray.missing_i u i 0 m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_3 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DegreePrefix n e i degrees ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i )))) ”
  &&  (((deg + ((Znth i u_data 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i u_data 0) degrees 0))
  **  (IntArray.missing_i deg (Znth i u_data 0) 0 n degrees )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
.

Definition solver_partial_solve_wit_4 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n degrees )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DegreePrefix n e i degrees ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i )))) ”
  &&  (((deg + ((Znth i u_data 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i deg (Znth i u_data 0) 0 n degrees )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
.

Definition solver_partial_solve_wit_5 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
|--
  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DegreePrefix n e i degrees ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i )))) ”
  &&  (((v + (i * sizeof(INT)))) # Int  |-> (Znth i v_data 0))
  **  (IntArray.missing_i v i 0 m v_data )
  **  (IntArray.full deg n ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) )
  **  (IntArray.full u m u_data )
  **  (IntArray.undef_full colors m )
.

Definition solver_partial_solve_wit_6 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full v m v_data )
  **  (IntArray.full deg n ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) )
  **  (IntArray.full u m u_data )
  **  (IntArray.undef_full colors m )
|--
  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DegreePrefix n e i degrees ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i )))) ”
  &&  (((deg + ((Znth i v_data 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i v_data 0) ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) 0))
  **  (IntArray.missing_i deg (Znth i v_data 0) 0 n ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.undef_full colors m )
.

Definition solver_partial_solve_wit_7 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (3 <= n)) (PreH4 : (n <= 50)) (PreH5 : ((n - 1 ) <= m)) (PreH6 : (m <= 1225)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH11 : (Pre n e )) (PreH12 : (0 <= i)) (PreH13 : (i <= m)) (PreH14 : (DegreePrefix n e i degrees )) (PreH15 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i ))))),
  (IntArray.full deg n ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.undef_full colors m )
|--
  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (DegreePrefix n e i degrees ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (2 * i )))) ”
  &&  (((deg + ((Znth i v_data 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i deg (Znth i v_data 0) 0 n ((@replace_Znth Z) ((Znth i u_data 0)) (((Znth (Znth i u_data 0) degrees 0) + 1 )) (degrees)) )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.undef_full colors m )
.

Definition solver_partial_solve_wit_8 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (deg: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (deg <> 0)) (PreH3 : (pivot = (-1))) (PreH4 : (3 <= n)) (PreH5 : (n <= 50)) (PreH6 : ((n - 1 ) <= m)) (PreH7 : (m <= 1225)) (PreH8 : (m = ((@Zlength (Z * Z)) (e)))) (PreH9 : (((@Zlength Z) (u_data)) = m)) (PreH10 : (((@Zlength Z) (v_data)) = m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH12 : (Pre n e )) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotPrefix n degrees i )) (PreH17 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 ))))),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
  **  (IntArray.full deg n degrees )
|--
  “ (i < n) ”
  &&  “ (deg <> 0) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotPrefix n degrees i ) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((0 <= (Znth x degrees 0)) /\ ((Znth x degrees 0) <= (n - 1 )))) ”
  &&  (((deg + (i * sizeof(INT)))) # Int  |-> (Znth i degrees 0))
  **  (IntArray.missing_i deg i 0 n degrees )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.undef_full colors m )
.

Definition solver_partial_solve_wit_9 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 2)) (PreH4 : (0 <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Z * Z)) (e)))) (PreH11 : (((@Zlength Z) (u_data)) = m)) (PreH12 : (((@Zlength Z) (v_data)) = m)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH14 : (Pre n e )) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotChoice n degrees pivot )) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (PivotColorPrefix e pivot i labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 2) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (PivotColorPrefix e pivot i labels ) ”
  &&  (((u + (i * sizeof(INT)))) # Int  |-> (Znth i u_data 0))
  **  (IntArray.missing_i u i 0 m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_10 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) <> pivot)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 2)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ ((Znth i u_data 0) <> pivot) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 2) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (PivotColorPrefix e pivot i labels ) ”
  &&  (((v + (i * sizeof(INT)))) # Int  |-> (Znth i v_data 0))
  **  (IntArray.missing_i v i 0 m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_11 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) = pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ ((Znth i v_data 0) = pivot) ”
  &&  “ ((Znth i u_data 0) <> pivot) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 2) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (PivotColorPrefix e pivot i labels ) ”
  &&  (((colors + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_12 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) = pivot)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 2)) (PreH5 : (0 <= pivot)) (PreH6 : (pivot < n)) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (PivotColorPrefix e pivot i labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ ((Znth i u_data 0) = pivot) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 2) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (PivotColorPrefix e pivot i labels ) ”
  &&  (((colors + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_13 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> pivot)) (PreH2 : ((Znth i u_data 0) <> pivot)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 2)) (PreH6 : (0 <= pivot)) (PreH7 : (pivot < n)) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (PivotColorPrefix e pivot i labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ ((Znth i v_data 0) <> pivot) ”
  &&  “ ((Znth i u_data 0) <> pivot) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 2) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (PivotColorPrefix e pivot i labels ) ”
  &&  (((colors + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_14 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 1)) (PreH19 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (first = 1) ”
  &&  “ (CompleteColorPrefix e i first labels ) ”
  &&  (((u + (i * sizeof(INT)))) # Int  |-> (Znth i u_data 0))
  **  (IntArray.missing_i u i 0 m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_15 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < m)) (PreH2 : (deg <> 0)) (PreH3 : (kinds = 3)) (PreH4 : (pivot = (-1))) (PreH5 : (3 <= n)) (PreH6 : (n <= 50)) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (m <= 1225)) (PreH9 : (m = ((@Zlength (Z * Z)) (e)))) (PreH10 : (((@Zlength Z) (u_data)) = m)) (PreH11 : (((@Zlength Z) (v_data)) = m)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH13 : (Pre n e )) (PreH14 : (DegreePrefix n e m degrees )) (PreH15 : (PivotChoice n degrees pivot )) (PreH16 : (0 <= i)) (PreH17 : (i <= m)) (PreH18 : (first = 0)) (PreH19 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (first = 0) ”
  &&  “ (CompleteColorPrefix e i first labels ) ”
  &&  (((u + (i * sizeof(INT)))) # Int  |-> (Znth i u_data 0))
  **  (IntArray.missing_i u i 0 m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_16 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) <> 0)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 3)) (PreH5 : (pivot = (-1))) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Z * Z)) (e)))) (PreH11 : (((@Zlength Z) (u_data)) = m)) (PreH12 : (((@Zlength Z) (v_data)) = m)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH14 : (Pre n e )) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotChoice n degrees pivot )) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (first = 0)) (PreH20 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ ((Znth i u_data 0) <> 0) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (first = 0) ”
  &&  “ (CompleteColorPrefix e i first labels ) ”
  &&  (((v + (i * sizeof(INT)))) # Int  |-> (Znth i v_data 0))
  **  (IntArray.missing_i v i 0 m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_17 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i u_data 0) <> 0)) (PreH2 : (i < m)) (PreH3 : (deg <> 0)) (PreH4 : (kinds = 3)) (PreH5 : (pivot = (-1))) (PreH6 : (3 <= n)) (PreH7 : (n <= 50)) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (m <= 1225)) (PreH10 : (m = ((@Zlength (Z * Z)) (e)))) (PreH11 : (((@Zlength Z) (u_data)) = m)) (PreH12 : (((@Zlength Z) (v_data)) = m)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH14 : (Pre n e )) (PreH15 : (DegreePrefix n e m degrees )) (PreH16 : (PivotChoice n degrees pivot )) (PreH17 : (0 <= i)) (PreH18 : (i <= m)) (PreH19 : (first = 1)) (PreH20 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ ((Znth i u_data 0) <> 0) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (first = 1) ”
  &&  “ (CompleteColorPrefix e i first labels ) ”
  &&  (((v + (i * sizeof(INT)))) # Int  |-> (Znth i v_data 0))
  **  (IntArray.missing_i v i 0 m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_18 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (first = 0) ”
  &&  “ ((Znth i u_data 0) = 0) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (first = 0) ”
  &&  “ (CompleteColorPrefix e i first labels ) ”
  &&  (((colors + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_19 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i u_data 0) = 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (first <> 0) ”
  &&  “ ((Znth i u_data 0) = 0) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (first = 1) ”
  &&  “ (CompleteColorPrefix e i first labels ) ”
  &&  (((colors + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_20 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first <> 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 1)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (first <> 0) ”
  &&  “ ((Znth i v_data 0) = 0) ”
  &&  “ ((Znth i u_data 0) <> 0) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (first = 1) ”
  &&  “ (CompleteColorPrefix e i first labels ) ”
  &&  (((colors + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_21 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : (first = 0)) (PreH2 : ((Znth i v_data 0) = 0)) (PreH3 : ((Znth i u_data 0) <> 0)) (PreH4 : (i < m)) (PreH5 : (deg <> 0)) (PreH6 : (kinds = 3)) (PreH7 : (pivot = (-1))) (PreH8 : (3 <= n)) (PreH9 : (n <= 50)) (PreH10 : ((n - 1 ) <= m)) (PreH11 : (m <= 1225)) (PreH12 : (m = ((@Zlength (Z * Z)) (e)))) (PreH13 : (((@Zlength Z) (u_data)) = m)) (PreH14 : (((@Zlength Z) (v_data)) = m)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH16 : (Pre n e )) (PreH17 : (DegreePrefix n e m degrees )) (PreH18 : (PivotChoice n degrees pivot )) (PreH19 : (0 <= i)) (PreH20 : (i <= m)) (PreH21 : (first = 0)) (PreH22 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ (first = 0) ”
  &&  “ ((Znth i v_data 0) = 0) ”
  &&  “ ((Znth i u_data 0) <> 0) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (first = 0) ”
  &&  “ (CompleteColorPrefix e i first labels ) ”
  &&  (((colors + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_22 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 1)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ ((Znth i v_data 0) <> 0) ”
  &&  “ ((Znth i u_data 0) <> 0) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (first = 1) ”
  &&  “ (CompleteColorPrefix e i first labels ) ”
  &&  (((colors + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_23 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (labels: (@list Z)) (deg: Z) (kinds: Z) (pivot: Z) (i: Z) (first: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth i v_data 0) <> 0)) (PreH2 : ((Znth i u_data 0) <> 0)) (PreH3 : (i < m)) (PreH4 : (deg <> 0)) (PreH5 : (kinds = 3)) (PreH6 : (pivot = (-1))) (PreH7 : (3 <= n)) (PreH8 : (n <= 50)) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (m <= 1225)) (PreH11 : (m = ((@Zlength (Z * Z)) (e)))) (PreH12 : (((@Zlength Z) (u_data)) = m)) (PreH13 : (((@Zlength Z) (v_data)) = m)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant))))))) (PreH15 : (Pre n e )) (PreH16 : (DegreePrefix n e m degrees )) (PreH17 : (PivotChoice n degrees pivot )) (PreH18 : (0 <= i)) (PreH19 : (i <= m)) (PreH20 : (first = 0)) (PreH21 : (CompleteColorPrefix e i first labels )),
  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.undef_seg colors i m )
  **  (IntArray.full deg n degrees )
|--
  “ ((Znth i v_data 0) <> 0) ”
  &&  “ ((Znth i u_data 0) <> 0) ”
  &&  “ (i < m) ”
  &&  “ (deg <> 0) ”
  &&  “ (kinds = 3) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (m <= 1225) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> (((((0 <= (Znth k u_data 0)) /\ ((Znth k u_data 0) < n)) /\ ((0 <= (Znth k v_data 0)) /\ ((Znth k v_data 0) < n))) /\ ((Znth k u_data 0) = ((@fst Z Z) ((Znth k e inhabitant))))) /\ ((Znth k v_data 0) = ((@snd Z Z) ((Znth k e inhabitant)))))) ”
  &&  “ (Pre n e ) ”
  &&  “ (DegreePrefix n e m degrees ) ”
  &&  “ (PivotChoice n degrees pivot ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (first = 0) ”
  &&  “ (CompleteColorPrefix e i first labels ) ”
  &&  (((colors + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg colors (i + 1 ) m )
  **  (IntArray.full v m v_data )
  **  (IntArray.full u m u_data )
  **  (IntArray.seg colors 0 i labels )
  **  (IntArray.full deg n degrees )
.

Definition solver_partial_solve_wit_24 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (result: (@list Z)) (deg: Z) (pivot: Z) (kinds: Z)  (PreH1 : (deg <> 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : (0 <= pivot)) (PreH5 : (pivot < n)) (PreH6 : (kinds = 2)) (PreH7 : (m = ((@Zlength (Z * Z)) (e)))) (PreH8 : (((@Zlength Z) (u_data)) = m)) (PreH9 : (((@Zlength Z) (v_data)) = m)) (PreH10 : (Pre n e )) (PreH11 : (((@Zlength Z) (result)) = m)) (PreH12 : (Spec n e ((@pair Z (@list Z)) (kinds) (result)) )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result )
  **  (IntArray.full deg n degrees )
|--
  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (kinds = 2) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ (Pre n e ) ”
  &&  “ (((@Zlength Z) (result)) = m) ”
  &&  “ (Spec n e ((@pair Z (@list Z)) (kinds) (result)) ) ”
  &&  (IntArray.full deg n degrees )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result )
.

Definition solver_partial_solve_wit_25 :=
forall (e: (@list (Z * Z))) (u_data: (@list Z)) (v_data: (@list Z)) (n: Z) (m: Z) (u: Z) (v: Z) (colors: Z) (degrees: (@list Z)) (result: (@list Z)) (deg: Z) (pivot: Z) (kinds: Z)  (PreH1 : (deg <> 0)) (PreH2 : (3 <= n)) (PreH3 : (n <= 50)) (PreH4 : (pivot = (-1))) (PreH5 : (kinds = 3)) (PreH6 : (m = ((@Zlength (Z * Z)) (e)))) (PreH7 : (((@Zlength Z) (u_data)) = m)) (PreH8 : (((@Zlength Z) (v_data)) = m)) (PreH9 : (Pre n e )) (PreH10 : (((@Zlength Z) (result)) = m)) (PreH11 : (Spec n e ((@pair Z (@list Z)) (kinds) (result)) )),
  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result )
  **  (IntArray.full deg n degrees )
|--
  “ (deg <> 0) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (pivot = (-1)) ”
  &&  “ (kinds = 3) ”
  &&  “ (m = ((@Zlength (Z * Z)) (e))) ”
  &&  “ (((@Zlength Z) (u_data)) = m) ”
  &&  “ (((@Zlength Z) (v_data)) = m) ”
  &&  “ (Pre n e ) ”
  &&  “ (((@Zlength Z) (result)) = m) ”
  &&  “ (Spec n e ((@pair Z (@list Z)) (kinds) (result)) ) ”
  &&  (IntArray.full deg n degrees )
  **  (IntArray.full u m u_data )
  **  (IntArray.full v m v_data )
  **  (IntArray.full colors m result )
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
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Axiom proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Axiom proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Axiom proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Axiom proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Axiom proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Axiom proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Axiom proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Axiom proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Axiom proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Axiom proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Axiom proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Axiom proof_of_solver_safety_wit_43 : solver_safety_wit_43.
Axiom proof_of_solver_safety_wit_44 : solver_safety_wit_44.
Axiom proof_of_solver_safety_wit_45 : solver_safety_wit_45.
Axiom proof_of_solver_safety_wit_46 : solver_safety_wit_46.
Axiom proof_of_solver_safety_wit_47 : solver_safety_wit_47.
Axiom proof_of_solver_safety_wit_48 : solver_safety_wit_48.
Axiom proof_of_solver_safety_wit_49 : solver_safety_wit_49.
Axiom proof_of_solver_safety_wit_50 : solver_safety_wit_50.
Axiom proof_of_solver_safety_wit_51 : solver_safety_wit_51.
Axiom proof_of_solver_safety_wit_52 : solver_safety_wit_52.
Axiom proof_of_solver_safety_wit_53 : solver_safety_wit_53.
Axiom proof_of_solver_safety_wit_54 : solver_safety_wit_54.
Axiom proof_of_solver_safety_wit_55 : solver_safety_wit_55.
Axiom proof_of_solver_safety_wit_56 : solver_safety_wit_56.
Axiom proof_of_solver_safety_wit_57 : solver_safety_wit_57.
Axiom proof_of_solver_safety_wit_58 : solver_safety_wit_58.
Axiom proof_of_solver_safety_wit_59 : solver_safety_wit_59.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Axiom proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Axiom proof_of_solver_entail_wit_9_3 : solver_entail_wit_9_3.
Axiom proof_of_solver_entail_wit_9_4 : solver_entail_wit_9_4.
Axiom proof_of_solver_entail_wit_9_5 : solver_entail_wit_9_5.
Axiom proof_of_solver_entail_wit_9_6 : solver_entail_wit_9_6.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.
Axiom proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11.
Axiom proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12.
Axiom proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13.
Axiom proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14.
Axiom proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15.
Axiom proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16.
Axiom proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17.
Axiom proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18.
Axiom proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19.
Axiom proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20.
Axiom proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21.
Axiom proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22.
Axiom proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23.
Axiom proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24.
Axiom proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25.

End VC_Correct.
