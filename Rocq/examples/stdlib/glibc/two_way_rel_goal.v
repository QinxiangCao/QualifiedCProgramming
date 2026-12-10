From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.two_way_rel_lib.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.

(*----- Function critical_factorization -----*)

Definition critical_factorization_safety_wit_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z)  (PreH1 : ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0)) X )) (PreH2 : (needle_len = n0)) (PreH3 : (0 < needle_len)) (PreH4 : (needle_len <= INT_MAX)),
  ((( &( "b" ) )) # UChar  |->_)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
  **  ((( &( "max_suffix" ) )) # Int  |->_)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition critical_factorization_safety_wit_2 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z)  (PreH1 : ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0)) X )) (PreH2 : (needle_len = n0)) (PreH3 : (0 < needle_len)) (PreH4 : (needle_len <= INT_MAX)),
  ((( &( "b" ) )) # UChar  |->_)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
  **  ((( &( "max_suffix" ) )) # Int  |->_)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_3 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z)  (PreH1 : ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0)) X )) (PreH2 : (needle_len = n0)) (PreH3 : (0 < needle_len)) (PreH4 : (needle_len <= INT_MAX)),
  ((( &( "b" ) )) # UChar  |->_)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
  **  ((( &( "max_suffix" ) )) # Int  |-> (-1))
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition critical_factorization_safety_wit_4 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z)  (PreH1 : ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0)) X )) (PreH2 : (needle_len = n0)) (PreH3 : (0 < needle_len)) (PreH4 : (needle_len <= INT_MAX)),
  ((( &( "b" ) )) # UChar  |->_)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
  **  ((( &( "max_suffix" ) )) # Int  |-> (-1))
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_5 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH2 : (needle_len = n0)) (PreH3 : (0 < needle_len)) (PreH4 : (needle_len <= INT_MAX)) (PreH5 : (0 <= j)) (PreH6 : (j <= needle_len)) (PreH7 : (0 < p)) (PreH8 : (p <= needle_len)) (PreH9 : (0 < k)) (PreH10 : (k <= p)) (PreH11 : (0 <= (max_suffix + 1 ))) (PreH12 : ((max_suffix + 1 ) <= j)) (PreH13 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH14 : ((j + k ) <= needle_len)) (PreH15 : (0 <= (max_suffix + k ))) (PreH16 : ((max_suffix + k ) < needle_len)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + k )) ”
.

Definition critical_factorization_safety_wit_6 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((j + k ) < needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 <= (max_suffix + 1 ))) (PreH13 : ((max_suffix + 1 ) <= j)) (PreH14 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH15 : ((j + k ) <= needle_len)) (PreH16 : (0 <= (max_suffix + k ))) (PreH17 : ((max_suffix + k ) < needle_len)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + k )) ”
.

Definition critical_factorization_safety_wit_7 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((j + k ) < needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 <= (max_suffix + 1 ))) (PreH13 : ((max_suffix + 1 ) <= j)) (PreH14 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH15 : ((j + k ) <= needle_len)) (PreH16 : (0 <= (max_suffix + k ))) (PreH17 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
|--
  “ ((max_suffix + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (max_suffix + k )) ”
.

Definition critical_factorization_safety_wit_8 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) < (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 <= (max_suffix + 1 ))) (PreH14 : ((max_suffix + 1 ) <= j)) (PreH15 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH16 : ((j + k ) <= needle_len)) (PreH17 : (0 <= (max_suffix + k ))) (PreH18 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
|--
  “ ((j + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + k )) ”
.

Definition critical_factorization_safety_wit_9 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) < (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 <= (max_suffix + 1 ))) (PreH14 : ((max_suffix + 1 ) <= j)) (PreH15 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH16 : ((j + k ) <= needle_len)) (PreH17 : (0 <= (max_suffix + k ))) (PreH18 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> (j + k ))
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_10 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) < (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 <= (max_suffix + 1 ))) (PreH14 : ((max_suffix + 1 ) <= j)) (PreH15 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH16 : ((j + k ) <= needle_len)) (PreH17 : (0 <= (max_suffix + k ))) (PreH18 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |-> (j + k ))
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
|--
  “ (((j + k ) - max_suffix ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((j + k ) - max_suffix )) ”
.

Definition critical_factorization_safety_wit_11 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : (k <> p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) <= j)) (PreH17 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH18 : ((j + k ) <= needle_len)) (PreH19 : (0 <= (max_suffix + k ))) (PreH20 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition critical_factorization_safety_wit_12 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : (k <> p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) <= j)) (PreH17 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH18 : ((j + k ) <= needle_len)) (PreH19 : (0 <= (max_suffix + k ))) (PreH20 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_13 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : (k = p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) <= j)) (PreH17 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH18 : ((j + k ) <= needle_len)) (PreH19 : (0 <= (max_suffix + k ))) (PreH20 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
|--
  “ ((j + p ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + p )) ”
.

Definition critical_factorization_safety_wit_14 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : (k = p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) <= j)) (PreH17 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH18 : ((j + k ) <= needle_len)) (PreH19 : (0 <= (max_suffix + k ))) (PreH20 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> (j + p ))
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_15 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) <= j)) (PreH16 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH17 : ((j + k ) <= needle_len)) (PreH18 : (0 <= (max_suffix + k ))) (PreH19 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> j)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition critical_factorization_safety_wit_16 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) <= j)) (PreH16 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH17 : ((j + k ) <= needle_len)) (PreH18 : (0 <= (max_suffix + k ))) (PreH19 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> j)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_17 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) <= j)) (PreH16 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH17 : ((j + k ) <= needle_len)) (PreH18 : (0 <= (max_suffix + k ))) (PreH19 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "max_suffix" ) )) # Int  |-> j)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_18 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((j + k ) >= needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 <= (max_suffix + 1 ))) (PreH13 : ((max_suffix + 1 ) <= j)) (PreH14 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH15 : ((j + k ) <= needle_len)) (PreH16 : (0 <= (max_suffix + k ))) (PreH17 : ((max_suffix + k ) < needle_len)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> p)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition critical_factorization_safety_wit_19 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((j + k ) >= needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 <= (max_suffix + 1 ))) (PreH13 : ((max_suffix + 1 ) <= j)) (PreH14 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH15 : ((j + k ) <= needle_len)) (PreH16 : (0 <= (max_suffix + k ))) (PreH17 : ((max_suffix + k ) < needle_len)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> p)
  **  ((( &( "max_suffix_rev" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_20 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((j + k ) >= needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 <= (max_suffix + 1 ))) (PreH13 : ((max_suffix + 1 ) <= j)) (PreH14 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH15 : ((j + k ) <= needle_len)) (PreH16 : (0 <= (max_suffix + k ))) (PreH17 : ((max_suffix + k ) < needle_len)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> p)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> (-1))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition critical_factorization_safety_wit_21 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((j + k ) >= needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 <= (max_suffix + 1 ))) (PreH13 : ((max_suffix + 1 ) <= j)) (PreH14 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH15 : ((j + k ) <= needle_len)) (PreH16 : (0 <= (max_suffix + k ))) (PreH17 : ((max_suffix + k ) < needle_len)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> p)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> (-1))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_22 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH2 : (needle_len = n0)) (PreH3 : (0 < needle_len)) (PreH4 : (needle_len <= INT_MAX)) (PreH5 : (0 <= j)) (PreH6 : (j <= needle_len)) (PreH7 : (0 < p)) (PreH8 : (p <= needle_len)) (PreH9 : (0 < k)) (PreH10 : (k <= p)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= (max_suffix + 1 ))) (PreH14 : ((max_suffix + 1 ) < needle_len)) (PreH15 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH16 : (0 <= (max_suffix_rev + 1 ))) (PreH17 : ((max_suffix_rev + 1 ) <= j)) (PreH18 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH19 : ((j + k ) <= needle_len)) (PreH20 : (0 <= (max_suffix_rev + k ))) (PreH21 : ((max_suffix_rev + k ) < needle_len)),
  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + k )) ”
.

Definition critical_factorization_safety_wit_23 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((j + k ) < needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) < needle_len)) (PreH16 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH17 : (0 <= (max_suffix_rev + 1 ))) (PreH18 : ((max_suffix_rev + 1 ) <= j)) (PreH19 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH20 : ((j + k ) <= needle_len)) (PreH21 : (0 <= (max_suffix_rev + k ))) (PreH22 : ((max_suffix_rev + k ) < needle_len)),
  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + k )) ”
.

Definition critical_factorization_safety_wit_24 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((j + k ) < needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) < needle_len)) (PreH16 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH17 : (0 <= (max_suffix_rev + 1 ))) (PreH18 : ((max_suffix_rev + 1 ) <= j)) (PreH19 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH20 : ((j + k ) <= needle_len)) (PreH21 : (0 <= (max_suffix_rev + k ))) (PreH22 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp)
|--
  “ ((max_suffix_rev + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (max_suffix_rev + k )) ”
.

Definition critical_factorization_safety_wit_25 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (max_suffix_rev + k ) needle0 0) < (Znth (j + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  “ ((j + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + k )) ”
.

Definition critical_factorization_safety_wit_26 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (max_suffix_rev + k ) needle0 0) < (Znth (j + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> (j + k ))
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_27 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (max_suffix_rev + k ) needle0 0) < (Znth (j + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |-> (j + k ))
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  “ (((j + k ) - max_suffix_rev ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((j + k ) - max_suffix_rev )) ”
.

Definition critical_factorization_safety_wit_28 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : (k <> p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix_rev + k ) needle0 0))) (PreH3 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= (max_suffix + 1 ))) (PreH18 : ((max_suffix + 1 ) < needle_len)) (PreH19 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH20 : (0 <= (max_suffix_rev + 1 ))) (PreH21 : ((max_suffix_rev + 1 ) <= j)) (PreH22 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH23 : ((j + k ) <= needle_len)) (PreH24 : (0 <= (max_suffix_rev + k ))) (PreH25 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition critical_factorization_safety_wit_29 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : (k <> p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix_rev + k ) needle0 0))) (PreH3 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= (max_suffix + 1 ))) (PreH18 : ((max_suffix + 1 ) < needle_len)) (PreH19 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH20 : (0 <= (max_suffix_rev + 1 ))) (PreH21 : ((max_suffix_rev + 1 ) <= j)) (PreH22 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH23 : ((j + k ) <= needle_len)) (PreH24 : (0 <= (max_suffix_rev + k ))) (PreH25 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_30 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : (k = p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix_rev + k ) needle0 0))) (PreH3 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= (max_suffix + 1 ))) (PreH18 : ((max_suffix + 1 ) < needle_len)) (PreH19 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH20 : (0 <= (max_suffix_rev + 1 ))) (PreH21 : ((max_suffix_rev + 1 ) <= j)) (PreH22 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH23 : ((j + k ) <= needle_len)) (PreH24 : (0 <= (max_suffix_rev + k ))) (PreH25 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  “ ((j + p ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + p )) ”
.

Definition critical_factorization_safety_wit_31 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : (k = p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix_rev + k ) needle0 0))) (PreH3 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= (max_suffix + 1 ))) (PreH18 : ((max_suffix + 1 ) < needle_len)) (PreH19 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH20 : (0 <= (max_suffix_rev + 1 ))) (PreH21 : ((max_suffix_rev + 1 ) <= j)) (PreH22 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH23 : ((j + k ) <= needle_len)) (PreH24 : (0 <= (max_suffix_rev + k ))) (PreH25 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> (j + p ))
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_32 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix_rev + k ) needle0 0))) (PreH2 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= (max_suffix + 1 ))) (PreH17 : ((max_suffix + 1 ) < needle_len)) (PreH18 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH19 : (0 <= (max_suffix_rev + 1 ))) (PreH20 : ((max_suffix_rev + 1 ) <= j)) (PreH21 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH22 : ((j + k ) <= needle_len)) (PreH23 : (0 <= (max_suffix_rev + k ))) (PreH24 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> j)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition critical_factorization_safety_wit_33 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix_rev + k ) needle0 0))) (PreH2 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= (max_suffix + 1 ))) (PreH17 : ((max_suffix + 1 ) < needle_len)) (PreH18 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH19 : (0 <= (max_suffix_rev + 1 ))) (PreH20 : ((max_suffix_rev + 1 ) <= j)) (PreH21 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH22 : ((j + k ) <= needle_len)) (PreH23 : (0 <= (max_suffix_rev + k ))) (PreH24 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> j)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_34 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix_rev + k ) needle0 0))) (PreH2 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= (max_suffix + 1 ))) (PreH17 : ((max_suffix + 1 ) < needle_len)) (PreH18 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH19 : (0 <= (max_suffix_rev + 1 ))) (PreH20 : ((max_suffix_rev + 1 ) <= j)) (PreH21 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH22 : ((j + k ) <= needle_len)) (PreH23 : (0 <= (max_suffix_rev + k ))) (PreH24 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> j)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_35 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((j + k ) >= needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) < needle_len)) (PreH16 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH17 : (0 <= (max_suffix_rev + 1 ))) (PreH18 : ((max_suffix_rev + 1 ) <= j)) (PreH19 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH20 : ((j + k ) <= needle_len)) (PreH21 : (0 <= (max_suffix_rev + k ))) (PreH22 : ((max_suffix_rev + k ) < needle_len)),
  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((max_suffix + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (max_suffix + 1 )) ”
.

Definition critical_factorization_safety_wit_36 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((j + k ) >= needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) < needle_len)) (PreH16 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH17 : (0 <= (max_suffix_rev + 1 ))) (PreH18 : ((max_suffix_rev + 1 ) <= j)) (PreH19 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH20 : ((j + k ) <= needle_len)) (PreH21 : (0 <= (max_suffix_rev + k ))) (PreH22 : ((max_suffix_rev + k ) < needle_len)),
  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((max_suffix_rev + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (max_suffix_rev + 1 )) ”
.

Definition critical_factorization_safety_wit_37 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((j + k ) >= needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) < needle_len)) (PreH16 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH17 : (0 <= (max_suffix_rev + 1 ))) (PreH18 : ((max_suffix_rev + 1 ) <= j)) (PreH19 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH20 : ((j + k ) <= needle_len)) (PreH21 : (0 <= (max_suffix_rev + k ))) (PreH22 : ((max_suffix_rev + k ) < needle_len)),
  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_38 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((j + k ) >= needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) < needle_len)) (PreH16 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH17 : (0 <= (max_suffix_rev + 1 ))) (PreH18 : ((max_suffix_rev + 1 ) <= j)) (PreH19 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH20 : ((j + k ) <= needle_len)) (PreH21 : (0 <= (max_suffix_rev + k ))) (PreH22 : ((max_suffix_rev + k ) < needle_len)),
  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_39 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((max_suffix_rev + 1 ) < (max_suffix + 1 ))) (PreH2 : ((j + k ) >= needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((max_suffix + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (max_suffix + 1 )) ”
.

Definition critical_factorization_safety_wit_40 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((max_suffix_rev + 1 ) < (max_suffix + 1 ))) (PreH2 : ((j + k ) >= needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_safety_wit_41 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((max_suffix_rev + 1 ) >= (max_suffix + 1 ))) (PreH2 : ((j + k ) >= needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> p)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((max_suffix_rev + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (max_suffix_rev + 1 )) ”
.

Definition critical_factorization_safety_wit_42 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((max_suffix_rev + 1 ) >= (max_suffix + 1 ))) (PreH2 : ((j + k ) >= needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  ((( &( "max_suffix" ) )) # Int  |-> max_suffix)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max_suffix_rev" ) )) # Int  |-> max_suffix_rev)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "period" ) )) # Ptr  |-> period)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> p)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition critical_factorization_entail_wit_1 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z)  (PreH1 : ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0)) X )) (PreH2 : (needle_len = n0)) (PreH3 : (0 < needle_len)) (PreH4 : (needle_len <= INT_MAX)),
  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) ((-1)) (0) (1) (1)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= ((-1) + 1 )) ”
  &&  “ (((-1) + 1 ) <= 0) ”
  &&  “ (((1 + (-1) ) + 1 ) <= needle_len) ”
  &&  “ ((0 + 1 ) <= needle_len) ”
  &&  “ (0 <= ((-1) + 1 )) ”
  &&  “ (((-1) + 1 ) < needle_len) ”
  &&  ((period) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z)  (PreH1 : ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0)) X )) (PreH2 : (needle_len = n0)) (PreH3 : (0 < needle_len)) (PreH4 : (needle_len <= INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) ((-1)) (0) (1) (1)) X ) ”
  &&  emp
).

Definition critical_factorization_entail_wit_1_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z)  (PreH1 : ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0)) X )) (PreH2 : (needle_len = n0)) (PreH3 : (0 < needle_len)) (PreH4 : (needle_len <= INT_MAX)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) ((-1)) (0) (1) (1)) X )
.

Definition critical_factorization_entail_wit_2_1 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) < (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 <= (max_suffix + 1 ))) (PreH14 : ((max_suffix + 1 ) <= j)) (PreH15 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH16 : ((j + k ) <= needle_len)) (PreH17 : (0 <= (max_suffix + k ))) (PreH18 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) ((j + k )) (1) (((j + k ) - max_suffix ))) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= (j + k )) ”
  &&  “ ((j + k ) <= needle_len) ”
  &&  “ (0 < ((j + k ) - max_suffix )) ”
  &&  “ (((j + k ) - max_suffix ) <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= ((j + k ) - max_suffix )) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) <= (j + k )) ”
  &&  “ (((((j + k ) - max_suffix ) + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ (((j + k ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) < (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 <= (max_suffix + 1 ))) (PreH14 : ((max_suffix + 1 ) <= j)) (PreH15 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH16 : ((j + k ) <= needle_len)) (PreH17 : (0 <= (max_suffix + k ))) (PreH18 : ((max_suffix + k ) < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) ((j + k )) (1) (((j + k ) - max_suffix ))) X ) ”
  &&  emp
).

Definition critical_factorization_entail_wit_2_1_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) < (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 <= (max_suffix + 1 ))) (PreH14 : ((max_suffix + 1 ) <= j)) (PreH15 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH16 : ((j + k ) <= needle_len)) (PreH17 : (0 <= (max_suffix + k ))) (PreH18 : ((max_suffix + k ) < needle_len)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) ((j + k )) (1) (((j + k ) - max_suffix ))) X )
.

Definition critical_factorization_entail_wit_2_2 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : (k <> p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) <= j)) (PreH17 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH18 : ((j + k ) <= needle_len)) (PreH19 : (0 <= (max_suffix + k ))) (PreH20 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) ((k + 1 )) (p)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= needle_len) ”
  &&  “ (0 < p) ”
  &&  “ (p <= needle_len) ”
  &&  “ (0 < (k + 1 )) ”
  &&  “ ((k + 1 ) <= p) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) <= j) ”
  &&  “ (((p + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ ((j + (k + 1 ) ) <= needle_len) ”
  &&  “ (0 <= (max_suffix + (k + 1 ) )) ”
  &&  “ ((max_suffix + (k + 1 ) ) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : (k <> p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) <= j)) (PreH17 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH18 : ((j + k ) <= needle_len)) (PreH19 : (0 <= (max_suffix + k ))) (PreH20 : ((max_suffix + k ) < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) ((k + 1 )) (p)) X ) ”
  &&  emp
).

Definition critical_factorization_entail_wit_2_2_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : (k <> p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) <= j)) (PreH17 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH18 : ((j + k ) <= needle_len)) (PreH19 : (0 <= (max_suffix + k ))) (PreH20 : ((max_suffix + k ) < needle_len)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) ((k + 1 )) (p)) X )
.

Definition critical_factorization_entail_wit_2_3 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : (k = p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) <= j)) (PreH17 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH18 : ((j + k ) <= needle_len)) (PreH19 : (0 <= (max_suffix + k ))) (PreH20 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) ((j + p )) (1) (p)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= (j + p )) ”
  &&  “ ((j + p ) <= needle_len) ”
  &&  “ (0 < p) ”
  &&  “ (p <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= p) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) <= (j + p )) ”
  &&  “ (((p + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ (((j + p ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : (k = p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) <= j)) (PreH17 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH18 : ((j + k ) <= needle_len)) (PreH19 : (0 <= (max_suffix + k ))) (PreH20 : ((max_suffix + k ) < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) ((j + p )) (1) (p)) X ) ”
  &&  emp
).

Definition critical_factorization_entail_wit_2_3_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : (k = p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) <= j)) (PreH17 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH18 : ((j + k ) <= needle_len)) (PreH19 : (0 <= (max_suffix + k ))) (PreH20 : ((max_suffix + k ) < needle_len)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) ((j + p )) (1) (p)) X )
.

Definition critical_factorization_entail_wit_2_4 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) <= j)) (PreH16 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH17 : ((j + k ) <= needle_len)) (PreH18 : (0 <= (max_suffix + k ))) (PreH19 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  ((period) # Int  |->_)
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (j) ((j + 1 )) (1) (1)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (j + 1 )) ”
  &&  “ (((1 + j ) + 1 ) <= needle_len) ”
  &&  “ (((j + 1 ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) <= j)) (PreH16 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH17 : ((j + k ) <= needle_len)) (PreH18 : (0 <= (max_suffix + k ))) (PreH19 : ((max_suffix + k ) < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (j) ((j + 1 )) (1) (1)) X ) ”
  &&  emp
).

Definition critical_factorization_entail_wit_2_4_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix + k ) needle0 0))) (PreH2 : ((Znth (j + k ) needle0 0) >= (Znth (max_suffix + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) <= j)) (PreH16 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH17 : ((j + k ) <= needle_len)) (PreH18 : (0 <= (max_suffix + k ))) (PreH19 : ((max_suffix + k ) < needle_len)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (j) ((j + 1 )) (1) (1)) X )
.

Definition critical_factorization_entail_wit_3 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((j + k ) >= needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 <= (max_suffix + 1 ))) (PreH13 : ((max_suffix + 1 ) <= j)) (PreH14 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH15 : ((j + k ) <= needle_len)) (PreH16 : (0 <= (max_suffix + k ))) (PreH17 : ((max_suffix + k ) < needle_len)),
  ((period) # Int  |-> p)
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (mp: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) ((-1)) (0) (1) (1) (max_suffix) (mp)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) < needle_len) ”
  &&  “ (((mp + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ (0 <= ((-1) + 1 )) ”
  &&  “ (((-1) + 1 ) <= 0) ”
  &&  “ (((1 + (-1) ) + 1 ) <= needle_len) ”
  &&  “ ((0 + 1 ) <= needle_len) ”
  &&  “ (0 <= ((-1) + 1 )) ”
  &&  “ (((-1) + 1 ) < needle_len) ”
  &&  ((period) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((j + k ) >= needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 <= (max_suffix + 1 ))) (PreH13 : ((max_suffix + 1 ) <= j)) (PreH14 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH15 : ((j + k ) <= needle_len)) (PreH16 : (0 <= (max_suffix + k ))) (PreH17 : ((max_suffix + k ) < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) ((-1)) (0) (1) (1) (max_suffix) (p)) X ) ”
  &&  emp
).

Definition critical_factorization_entail_wit_3_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((j + k ) >= needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 <= (max_suffix + 1 ))) (PreH13 : ((max_suffix + 1 ) <= j)) (PreH14 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH15 : ((j + k ) <= needle_len)) (PreH16 : (0 <= (max_suffix + k ))) (PreH17 : ((max_suffix + k ) < needle_len)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) ((-1)) (0) (1) (1) (max_suffix) (p)) X )
.

Definition critical_factorization_entail_wit_4_1 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (max_suffix_rev + k ) needle0 0) < (Znth (j + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  EX (mp_2: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) ((j + k )) (1) (((j + k ) - max_suffix_rev )) (max_suffix) (mp_2)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= (j + k )) ”
  &&  “ ((j + k ) <= needle_len) ”
  &&  “ (0 < ((j + k ) - max_suffix_rev )) ”
  &&  “ (((j + k ) - max_suffix_rev ) <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= ((j + k ) - max_suffix_rev )) ”
  &&  “ (0 < mp_2) ”
  &&  “ (mp_2 <= needle_len) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) < needle_len) ”
  &&  “ (((mp_2 + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (max_suffix_rev + 1 )) ”
  &&  “ ((max_suffix_rev + 1 ) <= (j + k )) ”
  &&  “ (((((j + k ) - max_suffix_rev ) + max_suffix_rev ) + 1 ) <= needle_len) ”
  &&  “ (((j + k ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (max_suffix_rev + 1 )) ”
  &&  “ ((max_suffix_rev + 1 ) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp_2)
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (max_suffix_rev + k ) needle0 0) < (Znth (j + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) ((j + k )) (1) (((j + k ) - max_suffix_rev )) (max_suffix) (mp)) X ) ”
  &&  emp
).

Definition critical_factorization_entail_wit_4_1_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (max_suffix_rev + k ) needle0 0) < (Znth (j + k ) needle0 0))) (PreH2 : ((j + k ) < needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) ((j + k )) (1) (((j + k ) - max_suffix_rev )) (max_suffix) (mp)) X )
.

Definition critical_factorization_entail_wit_4_2 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : (k <> p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix_rev + k ) needle0 0))) (PreH3 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= (max_suffix + 1 ))) (PreH18 : ((max_suffix + 1 ) < needle_len)) (PreH19 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH20 : (0 <= (max_suffix_rev + 1 ))) (PreH21 : ((max_suffix_rev + 1 ) <= j)) (PreH22 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH23 : ((j + k ) <= needle_len)) (PreH24 : (0 <= (max_suffix_rev + k ))) (PreH25 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  EX (mp_2: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) ((k + 1 )) (p) (max_suffix) (mp_2)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= needle_len) ”
  &&  “ (0 < p) ”
  &&  “ (p <= needle_len) ”
  &&  “ (0 < (k + 1 )) ”
  &&  “ ((k + 1 ) <= p) ”
  &&  “ (0 < mp_2) ”
  &&  “ (mp_2 <= needle_len) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) < needle_len) ”
  &&  “ (((mp_2 + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (max_suffix_rev + 1 )) ”
  &&  “ ((max_suffix_rev + 1 ) <= j) ”
  &&  “ (((p + max_suffix_rev ) + 1 ) <= needle_len) ”
  &&  “ ((j + (k + 1 ) ) <= needle_len) ”
  &&  “ (0 <= (max_suffix_rev + (k + 1 ) )) ”
  &&  “ ((max_suffix_rev + (k + 1 ) ) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp_2)
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : (k <> p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix_rev + k ) needle0 0))) (PreH3 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= (max_suffix + 1 ))) (PreH18 : ((max_suffix + 1 ) < needle_len)) (PreH19 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH20 : (0 <= (max_suffix_rev + 1 ))) (PreH21 : ((max_suffix_rev + 1 ) <= j)) (PreH22 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH23 : ((j + k ) <= needle_len)) (PreH24 : (0 <= (max_suffix_rev + k ))) (PreH25 : ((max_suffix_rev + k ) < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) ((k + 1 )) (p) (max_suffix) (mp)) X ) ”
  &&  emp
).

Definition critical_factorization_entail_wit_4_2_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : (k <> p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix_rev + k ) needle0 0))) (PreH3 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= (max_suffix + 1 ))) (PreH18 : ((max_suffix + 1 ) < needle_len)) (PreH19 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH20 : (0 <= (max_suffix_rev + 1 ))) (PreH21 : ((max_suffix_rev + 1 ) <= j)) (PreH22 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH23 : ((j + k ) <= needle_len)) (PreH24 : (0 <= (max_suffix_rev + k ))) (PreH25 : ((max_suffix_rev + k ) < needle_len)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) ((k + 1 )) (p) (max_suffix) (mp)) X )
.

Definition critical_factorization_entail_wit_4_3 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : (k = p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix_rev + k ) needle0 0))) (PreH3 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= (max_suffix + 1 ))) (PreH18 : ((max_suffix + 1 ) < needle_len)) (PreH19 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH20 : (0 <= (max_suffix_rev + 1 ))) (PreH21 : ((max_suffix_rev + 1 ) <= j)) (PreH22 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH23 : ((j + k ) <= needle_len)) (PreH24 : (0 <= (max_suffix_rev + k ))) (PreH25 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  EX (mp_2: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) ((j + p )) (1) (p) (max_suffix) (mp_2)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= (j + p )) ”
  &&  “ ((j + p ) <= needle_len) ”
  &&  “ (0 < p) ”
  &&  “ (p <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= p) ”
  &&  “ (0 < mp_2) ”
  &&  “ (mp_2 <= needle_len) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) < needle_len) ”
  &&  “ (((mp_2 + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (max_suffix_rev + 1 )) ”
  &&  “ ((max_suffix_rev + 1 ) <= (j + p )) ”
  &&  “ (((p + max_suffix_rev ) + 1 ) <= needle_len) ”
  &&  “ (((j + p ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (max_suffix_rev + 1 )) ”
  &&  “ ((max_suffix_rev + 1 ) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp_2)
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : (k = p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix_rev + k ) needle0 0))) (PreH3 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= (max_suffix + 1 ))) (PreH18 : ((max_suffix + 1 ) < needle_len)) (PreH19 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH20 : (0 <= (max_suffix_rev + 1 ))) (PreH21 : ((max_suffix_rev + 1 ) <= j)) (PreH22 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH23 : ((j + k ) <= needle_len)) (PreH24 : (0 <= (max_suffix_rev + k ))) (PreH25 : ((max_suffix_rev + k ) < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) ((j + p )) (1) (p) (max_suffix) (mp)) X ) ”
  &&  emp
).

Definition critical_factorization_entail_wit_4_3_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : (k = p)) (PreH2 : ((Znth (j + k ) needle0 0) = (Znth (max_suffix_rev + k ) needle0 0))) (PreH3 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH4 : ((j + k ) < needle_len)) (PreH5 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH6 : (needle_len = n0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= needle_len)) (PreH11 : (0 < p)) (PreH12 : (p <= needle_len)) (PreH13 : (0 < k)) (PreH14 : (k <= p)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= (max_suffix + 1 ))) (PreH18 : ((max_suffix + 1 ) < needle_len)) (PreH19 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH20 : (0 <= (max_suffix_rev + 1 ))) (PreH21 : ((max_suffix_rev + 1 ) <= j)) (PreH22 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH23 : ((j + k ) <= needle_len)) (PreH24 : (0 <= (max_suffix_rev + k ))) (PreH25 : ((max_suffix_rev + k ) < needle_len)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) ((j + p )) (1) (p) (max_suffix) (mp)) X )
.

Definition critical_factorization_entail_wit_4_4 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix_rev + k ) needle0 0))) (PreH2 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= (max_suffix + 1 ))) (PreH17 : ((max_suffix + 1 ) < needle_len)) (PreH18 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH19 : (0 <= (max_suffix_rev + 1 ))) (PreH20 : ((max_suffix_rev + 1 ) <= j)) (PreH21 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH22 : ((j + k ) <= needle_len)) (PreH23 : (0 <= (max_suffix_rev + k ))) (PreH24 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "a" ) )) # UChar  |-> (Znth (j + k ) needle0 0))
  **  ((( &( "b" ) )) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  ((period) # Int  |-> mp)
|--
  EX (mp_2: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (j) ((j + 1 )) (1) (1) (max_suffix) (mp_2)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= needle_len) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 < mp_2) ”
  &&  “ (mp_2 <= needle_len) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) < needle_len) ”
  &&  “ (((mp_2 + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (j + 1 )) ”
  &&  “ (((1 + j ) + 1 ) <= needle_len) ”
  &&  “ (((j + 1 ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) < needle_len) ”
  &&  ((( &( "a" ) )) # UChar  |->_)
  **  ((( &( "b" ) )) # UChar  |->_)
  **  ((period) # Int  |-> mp_2)
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix_rev + k ) needle0 0))) (PreH2 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= (max_suffix + 1 ))) (PreH17 : ((max_suffix + 1 ) < needle_len)) (PreH18 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH19 : (0 <= (max_suffix_rev + 1 ))) (PreH20 : ((max_suffix_rev + 1 ) <= j)) (PreH21 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH22 : ((j + k ) <= needle_len)) (PreH23 : (0 <= (max_suffix_rev + k ))) (PreH24 : ((max_suffix_rev + k ) < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (j) ((j + 1 )) (1) (1) (max_suffix) (mp)) X ) ”
  &&  emp
).

Definition critical_factorization_entail_wit_4_4_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((Znth (j + k ) needle0 0) <> (Znth (max_suffix_rev + k ) needle0 0))) (PreH2 : ((Znth (max_suffix_rev + k ) needle0 0) >= (Znth (j + k ) needle0 0))) (PreH3 : ((j + k ) < needle_len)) (PreH4 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH5 : (needle_len = n0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= needle_len)) (PreH10 : (0 < p)) (PreH11 : (p <= needle_len)) (PreH12 : (0 < k)) (PreH13 : (k <= p)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= (max_suffix + 1 ))) (PreH17 : ((max_suffix + 1 ) < needle_len)) (PreH18 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH19 : (0 <= (max_suffix_rev + 1 ))) (PreH20 : ((max_suffix_rev + 1 ) <= j)) (PreH21 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH22 : ((j + k ) <= needle_len)) (PreH23 : (0 <= (max_suffix_rev + k ))) (PreH24 : ((max_suffix_rev + k ) < needle_len)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (j) ((j + 1 )) (1) (1) (max_suffix) (mp)) X )
.

Definition critical_factorization_return_wit_1 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((max_suffix_rev + 1 ) >= (max_suffix + 1 ))) (PreH2 : ((j + k ) >= needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  ((period) # Int  |-> p)
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (mp_2: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * Z)) (((@maketuple Z Z) ((max_suffix_rev + 1 )) (mp_2)))) X ) ”
  &&  “ (0 < mp_2) ”
  &&  “ (mp_2 <= needle_len) ”
  &&  “ (0 <= (max_suffix_rev + 1 )) ”
  &&  “ ((max_suffix_rev + 1 ) < needle_len) ”
  &&  “ ((mp_2 + (max_suffix_rev + 1 ) ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp_2)
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((max_suffix_rev + 1 ) >= (max_suffix + 1 ))) (PreH2 : ((j + k ) >= needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * Z)) (((@maketuple Z Z) ((max_suffix_rev + 1 )) (p)))) X ) ”
  &&  emp
).

Definition critical_factorization_return_wit_1_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((max_suffix_rev + 1 ) >= (max_suffix + 1 ))) (PreH2 : ((j + k ) >= needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * Z)) (((@maketuple Z Z) ((max_suffix_rev + 1 )) (p)))) X )
.

Definition critical_factorization_return_wit_2 :=
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((max_suffix_rev + 1 ) < (max_suffix + 1 ))) (PreH2 : ((j + k ) >= needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  ((period) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (mp_2: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * Z)) (((@maketuple Z Z) ((max_suffix + 1 )) (mp_2)))) X ) ”
  &&  “ (0 < mp_2) ”
  &&  “ (mp_2 <= needle_len) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) < needle_len) ”
  &&  “ ((mp_2 + (max_suffix + 1 ) ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp_2)
) \/
(
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((max_suffix_rev + 1 ) < (max_suffix + 1 ))) (PreH2 : ((j + k ) >= needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * Z)) (((@maketuple Z Z) ((max_suffix + 1 )) (mp)))) X ) ”
  &&  emp
).

Definition critical_factorization_return_wit_2_split_goal_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle_len: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((max_suffix_rev + 1 ) < (max_suffix + 1 ))) (PreH2 : ((j + k ) >= needle_len)) (PreH3 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH4 : (needle_len = n0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= INT_MAX)) (PreH7 : (0 <= j)) (PreH8 : (j <= needle_len)) (PreH9 : (0 < p)) (PreH10 : (p <= needle_len)) (PreH11 : (0 < k)) (PreH12 : (k <= p)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= (max_suffix + 1 ))) (PreH16 : ((max_suffix + 1 ) < needle_len)) (PreH17 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH18 : (0 <= (max_suffix_rev + 1 ))) (PreH19 : ((max_suffix_rev + 1 ) <= j)) (PreH20 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH21 : ((j + k ) <= needle_len)) (PreH22 : (0 <= (max_suffix_rev + k ))) (PreH23 : ((max_suffix_rev + k ) < needle_len)),
  ((@safeExec unit (Z * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * Z)) (((@maketuple Z Z) ((max_suffix + 1 )) (mp)))) X )
.

Definition critical_factorization_partial_solve_wit_1 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((j + k ) < needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 <= (max_suffix + 1 ))) (PreH13 : ((max_suffix + 1 ) <= j)) (PreH14 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH15 : ((j + k ) <= needle_len)) (PreH16 : (0 <= (max_suffix + k ))) (PreH17 : ((max_suffix + k ) < needle_len)),
  ((period) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + k ) < needle_len) ”
  &&  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= needle_len) ”
  &&  “ (0 < p) ”
  &&  “ (p <= needle_len) ”
  &&  “ (0 < k) ”
  &&  “ (k <= p) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) <= j) ”
  &&  “ (((p + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ ((j + k ) <= needle_len) ”
  &&  “ (0 <= (max_suffix + k )) ”
  &&  “ ((max_suffix + k ) < needle_len) ”
  &&  (((needle + ((j + k ) * sizeof(UCHAR)))) # UChar  |-> (Znth (j + k ) needle0 0))
  **  (UCharArray.missing_i needle (j + k ) 0 needle_len needle0 )
  **  ((period) # Int  |->_)
.

Definition critical_factorization_partial_solve_wit_2 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (p: Z) (k: Z) (j: Z) (max_suffix: Z)  (PreH1 : ((j + k ) < needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 <= (max_suffix + 1 ))) (PreH13 : ((max_suffix + 1 ) <= j)) (PreH14 : (((p + max_suffix ) + 1 ) <= needle_len)) (PreH15 : ((j + k ) <= needle_len)) (PreH16 : (0 <= (max_suffix + k ))) (PreH17 : ((max_suffix + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)
|--
  “ ((j + k ) < needle_len) ”
  &&  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (first_loop_bind (needle0) (max_suffix) (j) (k) (p)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= needle_len) ”
  &&  “ (0 < p) ”
  &&  “ (p <= needle_len) ”
  &&  “ (0 < k) ”
  &&  “ (k <= p) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) <= j) ”
  &&  “ (((p + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ ((j + k ) <= needle_len) ”
  &&  “ (0 <= (max_suffix + k )) ”
  &&  “ ((max_suffix + k ) < needle_len) ”
  &&  (((needle + ((max_suffix + k ) * sizeof(UCHAR)))) # UChar  |-> (Znth (max_suffix + k ) needle0 0))
  **  (UCharArray.missing_i needle (max_suffix + k ) 0 needle_len needle0 )
  **  ((period) # Int  |->_)
.

Definition critical_factorization_partial_solve_wit_3 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((j + k ) < needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) < needle_len)) (PreH16 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH17 : (0 <= (max_suffix_rev + 1 ))) (PreH18 : ((max_suffix_rev + 1 ) <= j)) (PreH19 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH20 : ((j + k ) <= needle_len)) (PreH21 : (0 <= (max_suffix_rev + k ))) (PreH22 : ((max_suffix_rev + k ) < needle_len)),
  ((period) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + k ) < needle_len) ”
  &&  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= needle_len) ”
  &&  “ (0 < p) ”
  &&  “ (p <= needle_len) ”
  &&  “ (0 < k) ”
  &&  “ (k <= p) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) < needle_len) ”
  &&  “ (((mp + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (max_suffix_rev + 1 )) ”
  &&  “ ((max_suffix_rev + 1 ) <= j) ”
  &&  “ (((p + max_suffix_rev ) + 1 ) <= needle_len) ”
  &&  “ ((j + k ) <= needle_len) ”
  &&  “ (0 <= (max_suffix_rev + k )) ”
  &&  “ ((max_suffix_rev + k ) < needle_len) ”
  &&  (((needle + ((j + k ) * sizeof(UCHAR)))) # UChar  |-> (Znth (j + k ) needle0 0))
  **  (UCharArray.missing_i needle (j + k ) 0 needle_len needle0 )
  **  ((period) # Int  |-> mp)
.

Definition critical_factorization_partial_solve_wit_4 :=
forall (needle0: (@list Z)) (n0: Z) (X: ((Z * Z) -> (unit -> Prop))) (needle: Z) (needle_len: Z) (period: Z) (mp: Z) (max_suffix: Z) (p: Z) (k: Z) (j: Z) (max_suffix_rev: Z)  (PreH1 : ((j + k ) < needle_len)) (PreH2 : ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X )) (PreH3 : (needle_len = n0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= INT_MAX)) (PreH6 : (0 <= j)) (PreH7 : (j <= needle_len)) (PreH8 : (0 < p)) (PreH9 : (p <= needle_len)) (PreH10 : (0 < k)) (PreH11 : (k <= p)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= (max_suffix + 1 ))) (PreH15 : ((max_suffix + 1 ) < needle_len)) (PreH16 : (((mp + max_suffix ) + 1 ) <= needle_len)) (PreH17 : (0 <= (max_suffix_rev + 1 ))) (PreH18 : ((max_suffix_rev + 1 ) <= j)) (PreH19 : (((p + max_suffix_rev ) + 1 ) <= needle_len)) (PreH20 : ((j + k ) <= needle_len)) (PreH21 : (0 <= (max_suffix_rev + k ))) (PreH22 : ((max_suffix_rev + k ) < needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)
|--
  “ ((j + k ) < needle_len) ”
  &&  “ ((@safeExec unit (Z * Z)) (@ATrue unit) (second_loop_bind (needle0) (max_suffix_rev) (j) (k) (p) (max_suffix) (mp)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= needle_len) ”
  &&  “ (0 < p) ”
  &&  “ (p <= needle_len) ”
  &&  “ (0 < k) ”
  &&  “ (k <= p) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= (max_suffix + 1 )) ”
  &&  “ ((max_suffix + 1 ) < needle_len) ”
  &&  “ (((mp + max_suffix ) + 1 ) <= needle_len) ”
  &&  “ (0 <= (max_suffix_rev + 1 )) ”
  &&  “ ((max_suffix_rev + 1 ) <= j) ”
  &&  “ (((p + max_suffix_rev ) + 1 ) <= needle_len) ”
  &&  “ ((j + k ) <= needle_len) ”
  &&  “ (0 <= (max_suffix_rev + k )) ”
  &&  “ ((max_suffix_rev + k ) < needle_len) ”
  &&  (((needle + ((max_suffix_rev + k ) * sizeof(UCHAR)))) # UChar  |-> (Znth (max_suffix_rev + k ) needle0 0))
  **  (UCharArray.missing_i needle (max_suffix_rev + k ) 0 needle_len needle0 )
  **  ((period) # Int  |-> mp)
.

(*----- Function two_way_short_needle -----*)

Definition two_way_short_needle_safety_wit_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH2 : (INT_MIN <= retval_2)) (PreH3 : (retval_2 <= INT_MAX)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH5 : (0 < mp)) (PreH6 : (mp <= needle_len)) (PreH7 : (0 <= retval)) (PreH8 : (retval < needle_len)) (PreH9 : ((mp + retval ) <= needle_len)) (PreH10 : (haystack_len = hn)) (PreH11 : (needle_len = nn)) (PreH12 : (0 < needle_len)) (PreH13 : (needle_len <= 32)) (PreH14 : (0 < haystack_len)) (PreH15 : (haystack_len <= INT_MAX)) (PreH16 : (needle_len <= haystack_len)) (PreH17 : (haystack > 0)) (PreH18 : (needle > 0)) (PreH19 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_short_needle_safety_wit_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH6 : (0 < mp)) (PreH7 : (mp <= needle_len)) (PreH8 : (0 <= retval)) (PreH9 : (retval < needle_len)) (PreH10 : ((mp + retval ) <= needle_len)) (PreH11 : (haystack_len = hn)) (PreH12 : (needle_len = nn)) (PreH13 : (0 < needle_len)) (PreH14 : (needle_len <= 32)) (PreH15 : (0 < haystack_len)) (PreH16 : (haystack_len <= INT_MAX)) (PreH17 : (needle_len <= haystack_len)) (PreH18 : (haystack > 0)) (PreH19 : (needle > 0)) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  ((( &( "memory" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_short_needle_safety_wit_3 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH6 : (0 < mp)) (PreH7 : (mp <= needle_len)) (PreH8 : (0 <= retval)) (PreH9 : (retval < needle_len)) (PreH10 : ((mp + retval ) <= needle_len)) (PreH11 : (haystack_len = hn)) (PreH12 : (needle_len = nn)) (PreH13 : (0 < needle_len)) (PreH14 : (needle_len <= 32)) (PreH15 : (0 < haystack_len)) (PreH16 : (haystack_len <= INT_MAX)) (PreH17 : (needle_len <= haystack_len)) (PreH18 : (haystack > 0)) (PreH19 : (needle > 0)) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  ((( &( "memory" ) )) # Int  |-> 0)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_short_needle_safety_wit_4 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (haystack > 0)) (PreH3 : (needle > 0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= 32)) (PreH6 : (0 < haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= haystack_len)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= memory)) (PreH15 : (memory < needle_len)),
  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((haystack_len - needle_len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (haystack_len - needle_len )) ”
.

Definition two_way_short_needle_safety_wit_5 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (suffix > memory)) (PreH2 : (j <= (haystack_len - needle_len ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= haystack_len)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)),
  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (suffix * sizeof(UCHAR))))
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |-> suffix)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((suffix + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (suffix + j )) ”
.

Definition two_way_short_needle_safety_wit_6 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (suffix <= memory)) (PreH2 : (j <= (haystack_len - needle_len ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= haystack_len)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)),
  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (memory * sizeof(UCHAR))))
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |-> memory)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((memory + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (memory + j )) ”
.

Definition two_way_short_needle_safety_wit_7 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_8 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_9 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_short_needle_safety_wit_10 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_11 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ False ”
.

Definition two_way_short_needle_safety_wit_12 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (memory <= i)) (PreH21 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ False ”
.

Definition two_way_short_needle_safety_wit_13 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((suffix - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (suffix - 1 )) ”
.

Definition two_way_short_needle_safety_wit_14 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_15 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  ((( &( "i" ) )) # Int  |-> (suffix - 1 ))
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (((suffix - 1 ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((suffix - 1 ) + j )) ”
.

Definition two_way_short_needle_safety_wit_16 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH2 : (haystack > 0)) (PreH3 : (needle > 0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= 32)) (PreH6 : (0 < haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= (haystack_len - needle_len ))) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= memory)) (PreH15 : (memory < needle_len)) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_short_needle_safety_wit_17 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH2 : (haystack > 0)) (PreH3 : (needle > 0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= 32)) (PreH6 : (0 < haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= (haystack_len - needle_len ))) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= memory)) (PreH15 : (memory < needle_len)) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_18 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_19 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_20 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition two_way_short_needle_safety_wit_21 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_22 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ ((memory + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (memory + 1 )) ”
.

Definition two_way_short_needle_safety_wit_23 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory >= (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)) (PreH17 : (0 <= (i + 1 ))) (PreH18 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((memory + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (memory + 1 )) ”
.

Definition two_way_short_needle_safety_wit_24 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_short_needle_safety_wit_25 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory >= (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)) (PreH17 : (0 <= (i + 1 ))) (PreH18 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_short_needle_safety_wit_26 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory >= (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)) (PreH17 : (0 <= (i + 1 ))) (PreH18 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_27 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_28 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory >= (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)) (PreH17 : (0 <= (i + 1 ))) (PreH18 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_29 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_30 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : (memory >= (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ False ”
.

Definition two_way_short_needle_safety_wit_31 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) < (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (0 <= (i + 1 ))) (PreH20 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ False ”
.

Definition two_way_short_needle_safety_wit_32 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (0 <= (i + 1 ))) (PreH20 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ ((j + mp ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + mp )) ”
.

Definition two_way_short_needle_safety_wit_33 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (0 <= (i + 1 ))) (PreH20 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> (j + mp ))
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ ((needle_len - mp ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - mp )) ”
.

Definition two_way_short_needle_safety_wit_34 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (memory <= i)) (PreH21 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ ((j + ((i - suffix ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + ((i - suffix ) + 1 ) )) ”
.

Definition two_way_short_needle_safety_wit_35 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (memory <= i)) (PreH21 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ (((i - suffix ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - suffix ) + 1 )) ”
.

Definition two_way_short_needle_safety_wit_36 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (memory <= i)) (PreH21 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ ((i - suffix ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - suffix )) ”
.

Definition two_way_short_needle_safety_wit_37 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (memory <= i)) (PreH21 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_38 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (memory <= i)) (PreH21 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> (j + ((i - suffix ) + 1 ) ))
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_short_needle_safety_wit_39 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH6 : (0 < mp)) (PreH7 : (mp <= needle_len)) (PreH8 : (0 <= retval)) (PreH9 : (retval < needle_len)) (PreH10 : ((mp + retval ) <= needle_len)) (PreH11 : (haystack_len = hn)) (PreH12 : (needle_len = nn)) (PreH13 : (0 < needle_len)) (PreH14 : (needle_len <= 32)) (PreH15 : (0 < haystack_len)) (PreH16 : (haystack_len <= INT_MAX)) (PreH17 : (needle_len <= haystack_len)) (PreH18 : (haystack > 0)) (PreH19 : (needle > 0)) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth retval needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((needle_len - retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - retval )) ”
.

Definition two_way_short_needle_safety_wit_40 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval > (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth retval needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition two_way_short_needle_safety_wit_41 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval > (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth retval needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_42 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval <= (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth retval needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (((needle_len - retval ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((needle_len - retval ) + 1 )) ”
.

Definition two_way_short_needle_safety_wit_43 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval <= (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth retval needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((needle_len - retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - retval )) ”
.

Definition two_way_short_needle_safety_wit_44 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval <= (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth retval needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_45 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval > (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth retval needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> (retval + 1 ))
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_short_needle_safety_wit_46 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval <= (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth retval needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> ((needle_len - retval ) + 1 ))
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_short_needle_safety_wit_47 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH2 : (haystack > 0)) (PreH3 : (needle > 0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= 32)) (PreH6 : (0 < haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (0 <= j)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((haystack_len - needle_len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (haystack_len - needle_len )) ”
.

Definition two_way_short_needle_safety_wit_48 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (j: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (0 <= j)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)),
  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "haystack_char" ) )) # UChar  |->_)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((suffix + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (suffix + j )) ”
.

Definition two_way_short_needle_safety_wit_49 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (j: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (0 <= j)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (suffix + j ) hay0 0))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((suffix + j ) * sizeof(UCHAR))))
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_50 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth suffix needle0 0) <> phay_ch)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= ((suffix + j ) + 1 ))) (PreH16 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH17 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix + j ) + 1 ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition two_way_short_needle_safety_wit_51 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth suffix needle0 0) <> phay_ch)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= ((suffix + j ) + 1 ))) (PreH16 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH17 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix + j ) + 1 ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_52 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth suffix needle0 0) <> phay_ch)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= ((suffix + j ) + 1 ))) (PreH16 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH17 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix + j ) + 1 ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((haystack_len - needle_len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (haystack_len - needle_len )) ”
.

Definition two_way_short_needle_safety_wit_53 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((j + 1 ) > (haystack_len - needle_len ))) (PreH2 : ((Znth suffix needle0 0) <> phay_ch)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= ((suffix + j ) + 1 ))) (PreH17 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH18 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix + j ) + 1 ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_short_needle_safety_wit_54 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((j + 1 ) <= (haystack_len - needle_len ))) (PreH2 : ((Znth suffix needle0 0) <> phay_ch)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= ((suffix + j ) + 1 ))) (PreH17 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH18 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix + j ) + 1 ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth ((suffix + j ) + 1 ) hay0 0))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_55 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth suffix needle0 0) = phay_ch)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= ((suffix + j ) + 1 ))) (PreH16 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH17 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix + j ) + 1 ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((suffix + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (suffix + 1 )) ”
.

Definition two_way_short_needle_safety_wit_56 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth suffix needle0 0) = phay_ch)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= ((suffix + j ) + 1 ))) (PreH16 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH17 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix + j ) + 1 ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_57 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth suffix needle0 0) = phay_ch)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= ((suffix + j ) + 1 ))) (PreH16 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH17 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |-> (suffix + 1 ))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix + 1 ) * sizeof(UCHAR))))
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix + j ) + 1 ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (((suffix + 1 ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((suffix + 1 ) + j )) ”
.

Definition two_way_short_needle_safety_wit_58 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_59 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_60 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_short_needle_safety_wit_61 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_62 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ False ”
.

Definition two_way_short_needle_safety_wit_63 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (suffix + 1 ))) (PreH16 : ((suffix + 1 ) <= i)) (PreH17 : (i <= needle_len)) (PreH18 : (0 <= j)) (PreH19 : (j <= (haystack_len - needle_len ))) (PreH20 : (0 <= ((suffix + j ) + 1 ))) (PreH21 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH22 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= ((suffix + 1 ) + j ))) (PreH24 : (0 <= (i + j ))) (PreH25 : ((i + j ) <= haystack_len)) (PreH26 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ False ”
.

Definition two_way_short_needle_safety_wit_64 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((suffix - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (suffix - 1 )) ”
.

Definition two_way_short_needle_safety_wit_65 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_66 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  ((( &( "i" ) )) # Int  |-> (suffix - 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (((suffix - 1 ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((suffix - 1 ) + j )) ”
.

Definition two_way_short_needle_safety_wit_67 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH2 : (haystack > 0)) (PreH3 : (needle > 0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= 32)) (PreH6 : (0 < haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 < mp)) (PreH9 : (mp <= needle_len)) (PreH10 : (0 <= suffix)) (PreH11 : (suffix < needle_len)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 <= (i + 1 ))) (PreH15 : ((i + 1 ) <= (suffix + 1 ))) (PreH16 : (0 <= ((i + 1 ) + j ))) (PreH17 : (((i + 1 ) + j ) <= haystack_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition two_way_short_needle_safety_wit_68 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH2 : (haystack > 0)) (PreH3 : (needle > 0)) (PreH4 : (0 < needle_len)) (PreH5 : (needle_len <= 32)) (PreH6 : (0 < haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 < mp)) (PreH9 : (mp <= needle_len)) (PreH10 : (0 <= suffix)) (PreH11 : (suffix < needle_len)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 <= (i + 1 ))) (PreH15 : ((i + 1 ) <= (suffix + 1 ))) (PreH16 : (0 <= ((i + 1 ) + j ))) (PreH17 : (((i + 1 ) + j ) <= haystack_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_69 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_70 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_71 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition two_way_short_needle_safety_wit_72 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_73 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ (1 <> (INT_MIN)) ”
.

Definition two_way_short_needle_safety_wit_74 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= (suffix + 1 ))) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition two_way_short_needle_safety_wit_75 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= (suffix + 1 ))) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_76 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_77 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : (i = (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> phay_ch)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ False ”
.

Definition two_way_short_needle_safety_wit_78 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i <> (-1))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 <= (i + 1 ))) (PreH18 : ((i + 1 ) <= (suffix + 1 ))) (PreH19 : (0 <= ((i + 1 ) + j ))) (PreH20 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ False ”
.

Definition two_way_short_needle_safety_wit_79 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i <> (-1))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 <= (i + 1 ))) (PreH18 : ((i + 1 ) <= (suffix + 1 ))) (PreH19 : (0 <= ((i + 1 ) + j ))) (PreH20 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ ((j + mp ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + mp )) ”
.

Definition two_way_short_needle_safety_wit_80 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (suffix + 1 ))) (PreH16 : ((suffix + 1 ) <= i)) (PreH17 : (i <= needle_len)) (PreH18 : (0 <= j)) (PreH19 : (j <= (haystack_len - needle_len ))) (PreH20 : (0 <= ((suffix + j ) + 1 ))) (PreH21 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH22 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= ((suffix + 1 ) + j ))) (PreH24 : (0 <= (i + j ))) (PreH25 : ((i + j ) <= haystack_len)) (PreH26 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ ((j + ((i - suffix ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + ((i - suffix ) + 1 ) )) ”
.

Definition two_way_short_needle_safety_wit_81 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (suffix + 1 ))) (PreH16 : ((suffix + 1 ) <= i)) (PreH17 : (i <= needle_len)) (PreH18 : (0 <= j)) (PreH19 : (j <= (haystack_len - needle_len ))) (PreH20 : (0 <= ((suffix + j ) + 1 ))) (PreH21 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH22 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= ((suffix + 1 ) + j ))) (PreH24 : (0 <= (i + j ))) (PreH25 : ((i + j ) <= haystack_len)) (PreH26 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ (((i - suffix ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - suffix ) + 1 )) ”
.

Definition two_way_short_needle_safety_wit_82 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (suffix + 1 ))) (PreH16 : ((suffix + 1 ) <= i)) (PreH17 : (i <= needle_len)) (PreH18 : (0 <= j)) (PreH19 : (j <= (haystack_len - needle_len ))) (PreH20 : (0 <= ((suffix + j ) + 1 ))) (PreH21 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH22 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= ((suffix + 1 ) + j ))) (PreH24 : (0 <= (i + j ))) (PreH25 : ((i + j ) <= haystack_len)) (PreH26 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ ((i - suffix ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - suffix )) ”
.

Definition two_way_short_needle_safety_wit_83 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (suffix + 1 ))) (PreH16 : ((suffix + 1 ) <= i)) (PreH17 : (i <= needle_len)) (PreH18 : (0 <= j)) (PreH19 : (j <= (haystack_len - needle_len ))) (PreH20 : (0 <= ((suffix + j ) + 1 ))) (PreH21 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH22 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= ((suffix + 1 ) + j ))) (PreH24 : (0 <= (i + j ))) (PreH25 : ((i + j ) <= haystack_len)) (PreH26 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  ((( &( "haystack_char" ) )) # UChar  |-> (Znth (i + j ) hay0 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_short_needle_safety_wit_84 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_short_needle_safety_wit_85 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (0 <= j)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_short_needle_entail_wit_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH6 : (0 < mp)) (PreH7 : (mp <= needle_len)) (PreH8 : (0 <= retval)) (PreH9 : (retval < needle_len)) (PreH10 : ((mp + retval ) <= needle_len)) (PreH11 : (haystack_len = hn)) (PreH12 : (needle_len = nn)) (PreH13 : (0 < needle_len)) (PreH14 : (needle_len <= 32)) (PreH15 : (0 < haystack_len)) (PreH16 : (haystack_len <= INT_MAX)) (PreH17 : (needle_len <= haystack_len)) (PreH18 : (haystack > 0)) (PreH19 : (needle > 0)) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (retval) (mp) (0) (0)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= haystack_len) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < needle_len) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH6 : (0 < mp)) (PreH7 : (mp <= needle_len)) (PreH8 : (0 <= retval)) (PreH9 : (retval < needle_len)) (PreH10 : ((mp + retval ) <= needle_len)) (PreH11 : (haystack_len = hn)) (PreH12 : (needle_len = nn)) (PreH13 : (0 < needle_len)) (PreH14 : (needle_len <= 32)) (PreH15 : (0 < haystack_len)) (PreH16 : (haystack_len <= INT_MAX)) (PreH17 : (needle_len <= haystack_len)) (PreH18 : (haystack > 0)) (PreH19 : (needle > 0)) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (retval) (mp) (0) (0)) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH6 : (0 < mp)) (PreH7 : (mp <= needle_len)) (PreH8 : (0 <= retval)) (PreH9 : (retval < needle_len)) (PreH10 : ((mp + retval ) <= needle_len)) (PreH11 : (haystack_len = hn)) (PreH12 : (needle_len = nn)) (PreH13 : (0 < needle_len)) (PreH14 : (needle_len <= 32)) (PreH15 : (0 < haystack_len)) (PreH16 : (haystack_len <= INT_MAX)) (PreH17 : (needle_len <= haystack_len)) (PreH18 : (haystack > 0)) (PreH19 : (needle > 0)) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (retval) (mp) (0) (0)) X )
.

Definition two_way_short_needle_entail_wit_2_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (suffix > memory)) (PreH2 : (j <= (haystack_len - needle_len ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= haystack_len)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)),
  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((suffix + j ) * sizeof(UCHAR))))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (suffix * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (suffix)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (suffix <= suffix) ”
  &&  “ (memory <= suffix) ”
  &&  “ (suffix <= needle_len) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (suffix * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((suffix + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (suffix > memory)) (PreH2 : (j <= (haystack_len - needle_len ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= haystack_len)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (suffix)) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_2_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (suffix > memory)) (PreH2 : (j <= (haystack_len - needle_len ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= haystack_len)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (suffix)) X )
.

Definition two_way_short_needle_entail_wit_2_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (suffix <= memory)) (PreH2 : (j <= (haystack_len - needle_len ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= haystack_len)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)),
  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((memory + j ) * sizeof(UCHAR))))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (memory * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (memory)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (suffix <= memory) ”
  &&  “ (memory <= memory) ”
  &&  “ (memory <= needle_len) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (memory * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((memory + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (suffix <= memory)) (PreH2 : (j <= (haystack_len - needle_len ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= haystack_len)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (memory)) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_2_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (suffix <= memory)) (PreH2 : (j <= (haystack_len - needle_len ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= haystack_len)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (memory)) X )
.

Definition two_way_short_needle_entail_wit_3 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) ((i + 1 ))) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (suffix <= (i + 1 )) ”
  &&  “ (memory <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= needle_len) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + 1 ) + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) ((i + 1 ))) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_3_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) ((i + 1 ))) X )
.

Definition two_way_short_needle_entail_wit_4 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix - 1 ) + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((suffix - 1 ))) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (0 <= ((suffix - 1 ) + 1 )) ”
  &&  “ (((suffix - 1 ) + 1 ) <= suffix) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix - 1 ) + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((suffix - 1 ))) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_4_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (suffix <= i)) (PreH19 : (memory <= i)) (PreH20 : (i <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((suffix - 1 ))) X )
.

Definition two_way_short_needle_entail_wit_5 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((i - 1 ))) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= suffix) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i - 1 ) + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((i - 1 ))) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_5_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((i - 1 ))) X )
.

Definition two_way_short_needle_entail_wit_6_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (0 <= (i + 1 ))) (PreH20 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + mp )) ((needle_len - mp ))) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= (j + mp )) ”
  &&  “ ((j + mp ) <= haystack_len) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= (needle_len - mp )) ”
  &&  “ ((needle_len - mp ) < needle_len) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (0 <= (i + 1 ))) (PreH20 : ((i + 1 ) <= suffix)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + mp )) ((needle_len - mp ))) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_6_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (0 <= (i + 1 ))) (PreH20 : ((i + 1 ) <= suffix)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + mp )) ((needle_len - mp ))) X )
.

Definition two_way_short_needle_entail_wit_6_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (memory <= i)) (PreH21 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix ) + 1 ) )) (0)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= (j + ((i - suffix ) + 1 ) )) ”
  &&  “ ((j + ((i - suffix ) + 1 ) ) <= haystack_len) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < needle_len) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (memory <= i)) (PreH21 : (i <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix ) + 1 ) )) (0)) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_6_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)) (PreH19 : (suffix <= i)) (PreH20 : (memory <= i)) (PreH21 : (i <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix ) + 1 ) )) (0)) X )
.

Definition two_way_short_needle_entail_wit_7_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval > (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (retval) ((retval + 1 )) (0)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < (retval + 1 )) ”
  &&  “ ((retval + 1 ) <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval > (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (retval) ((retval + 1 )) (0)) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_7_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval > (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (retval) ((retval + 1 )) (0)) X )
.

Definition two_way_short_needle_entail_wit_7_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval <= (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (retval) (((needle_len - retval ) + 1 )) (0)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < ((needle_len - retval ) + 1 )) ”
  &&  “ (((needle_len - retval ) + 1 ) <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval <= (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  TT && emp 
|--
  “ (((nn - retval ) + 1 ) <= nn) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (retval) (((nn - retval ) + 1 )) (0)) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_7_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval <= (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (((nn - retval ) + 1 ) <= nn)
.

Definition two_way_short_needle_entail_wit_7_2_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval <= (needle_len - retval ))) (PreH2 : (retval_2 <> 0)) (PreH3 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH4 : (INT_MIN <= retval_2)) (PreH5 : (retval_2 <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH7 : (0 < mp)) (PreH8 : (mp <= needle_len)) (PreH9 : (0 <= retval)) (PreH10 : (retval < needle_len)) (PreH11 : ((mp + retval ) <= needle_len)) (PreH12 : (haystack_len = hn)) (PreH13 : (needle_len = nn)) (PreH14 : (0 < needle_len)) (PreH15 : (needle_len <= 32)) (PreH16 : (0 < haystack_len)) (PreH17 : (haystack_len <= INT_MAX)) (PreH18 : (needle_len <= haystack_len)) (PreH19 : (haystack > 0)) (PreH20 : (needle > 0)) (PreH21 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (retval) (((nn - retval ) + 1 )) (0)) X )
.

Definition two_way_short_needle_entail_wit_8 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (j: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (0 <= j)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= ((suffix + j ) + 1 )) ”
  &&  “ (((suffix + j ) + 1 ) <= haystack_len) ”
  &&  “ ((Znth (suffix + j ) hay0 0) = ((@Znth Z) ((suffix + j )) (hay0) (0))) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
.

Definition two_way_short_needle_entail_wit_9 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((j + 1 ) <= (haystack_len - needle_len ))) (PreH2 : ((Znth suffix needle0 0) <> phay_ch)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= ((suffix + j ) + 1 ))) (PreH17 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH18 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((((suffix + j ) + 1 ) + 1 ) * sizeof(UCHAR))))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) ((j + 1 ))) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= ((suffix + (j + 1 ) ) + 1 )) ”
  &&  “ (((suffix + (j + 1 ) ) + 1 ) <= haystack_len) ”
  &&  “ ((Znth ((suffix + j ) + 1 ) hay0 0) = ((@Znth Z) ((suffix + (j + 1 ) )) (hay0) (0))) ”
  &&  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix + (j + 1 ) ) + 1 ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((j + 1 ) <= (haystack_len - needle_len ))) (PreH2 : ((Znth suffix needle0 0) <> phay_ch)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= ((suffix + j ) + 1 ))) (PreH17 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH18 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  TT && emp 
|--
  “ ((Znth ((suffix + j ) + 1 ) hay0 0) = ((@Znth Z) ((suffix + (j + 1 ) )) (hay0) (0))) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) ((j + 1 ))) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_9_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((j + 1 ) <= (haystack_len - needle_len ))) (PreH2 : ((Znth suffix needle0 0) <> phay_ch)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= ((suffix + j ) + 1 ))) (PreH17 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH18 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((Znth ((suffix + j ) + 1 ) hay0 0) = ((@Znth Z) ((suffix + (j + 1 ) )) (hay0) (0)))
.

Definition two_way_short_needle_entail_wit_9_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((j + 1 ) <= (haystack_len - needle_len ))) (PreH2 : ((Znth suffix needle0 0) <> phay_ch)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= ((suffix + j ) + 1 ))) (PreH17 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH18 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) ((j + 1 ))) X )
.

Definition two_way_short_needle_entail_wit_10 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth suffix needle0 0) = phay_ch)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= ((suffix + j ) + 1 ))) (PreH16 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH17 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix + 1 ) * sizeof(UCHAR))))
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix + 1 ) + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) ((suffix + 1 ))) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= (suffix + 1 )) ”
  &&  “ ((suffix + 1 ) <= (suffix + 1 )) ”
  &&  “ ((suffix + 1 ) <= needle_len) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= ((suffix + j ) + 1 )) ”
  &&  “ (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j )) ”
  &&  “ (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j )) ”
  &&  “ (0 <= ((suffix + 1 ) + j )) ”
  &&  “ (0 <= ((suffix + 1 ) + j )) ”
  &&  “ (((suffix + 1 ) + j ) <= haystack_len) ”
  &&  “ (((suffix + 1 ) + j ) <= haystack_len) ”
  &&  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix + 1 ) + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth suffix needle0 0) = phay_ch)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= ((suffix + j ) + 1 ))) (PreH16 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH17 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) ((suffix + 1 ))) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_10_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth suffix needle0 0) = phay_ch)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= ((suffix + j ) + 1 ))) (PreH16 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH17 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) ((suffix + 1 ))) X )
.

Definition two_way_short_needle_entail_wit_11 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) ((i + 1 ))) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= (suffix + 1 )) ”
  &&  “ ((suffix + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= needle_len) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= ((suffix + j ) + 1 )) ”
  &&  “ (((suffix + j ) + 1 ) <= ((i + 1 ) + j )) ”
  &&  “ (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j )) ”
  &&  “ (0 <= ((suffix + 1 ) + j )) ”
  &&  “ (0 <= ((i + 1 ) + j )) ”
  &&  “ (((i + 1 ) + j ) <= haystack_len) ”
  &&  “ (((suffix + 1 ) + j ) <= haystack_len) ”
  &&  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + 1 ) + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) ((i + 1 ))) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_11_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) ((i + 1 ))) X )
.

Definition two_way_short_needle_entail_wit_12 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix - 1 ) + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) ((suffix - 1 ))) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= ((suffix - 1 ) + 1 )) ”
  &&  “ (((suffix - 1 ) + 1 ) <= (suffix + 1 )) ”
  &&  “ (0 <= (((suffix - 1 ) + 1 ) + j )) ”
  &&  “ ((((suffix - 1 ) + 1 ) + j ) <= haystack_len) ”
  &&  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix - 1 ) + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) ((suffix - 1 ))) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_12_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len <= i)) (PreH2 : (i >= needle_len)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (suffix + 1 ))) (PreH15 : ((suffix + 1 ) <= i)) (PreH16 : (i <= needle_len)) (PreH17 : (0 <= j)) (PreH18 : (j <= (haystack_len - needle_len ))) (PreH19 : (0 <= ((suffix + j ) + 1 ))) (PreH20 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH21 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= (i + j ))) (PreH24 : ((i + j ) <= haystack_len)) (PreH25 : (((suffix + 1 ) + j ) <= haystack_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) ((suffix - 1 ))) X )
.

Definition two_way_short_needle_entail_wit_13 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) ((i - 1 ))) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= (suffix + 1 )) ”
  &&  “ (0 <= (((i - 1 ) + 1 ) + j )) ”
  &&  “ ((((i - 1 ) + 1 ) + j ) <= haystack_len) ”
  &&  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i - 1 ) + j ) * sizeof(UCHAR))))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) ((i - 1 ))) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_13_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) ((i - 1 ))) X )
.

Definition two_way_short_needle_entail_wit_14_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i <> (-1))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 <= (i + 1 ))) (PreH18 : ((i + 1 ) <= (suffix + 1 ))) (PreH19 : (0 <= ((i + 1 ) + j ))) (PreH20 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) ((j + mp ))) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (0 <= (j + mp )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i <> (-1))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 <= (i + 1 ))) (PreH18 : ((i + 1 ) <= (suffix + 1 ))) (PreH19 : (0 <= ((i + 1 ) + j ))) (PreH20 : (((i + 1 ) + j ) <= haystack_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) ((j + mp ))) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_14_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i <> (-1))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 <= (i + 1 ))) (PreH18 : ((i + 1 ) <= (suffix + 1 ))) (PreH19 : (0 <= ((i + 1 ) + j ))) (PreH20 : (((i + 1 ) + j ) <= haystack_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) ((j + mp ))) X )
.

Definition two_way_short_needle_entail_wit_14_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (suffix + 1 ))) (PreH16 : ((suffix + 1 ) <= i)) (PreH17 : (i <= needle_len)) (PreH18 : (0 <= j)) (PreH19 : (j <= (haystack_len - needle_len ))) (PreH20 : (0 <= ((suffix + j ) + 1 ))) (PreH21 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH22 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= ((suffix + 1 ) + j ))) (PreH24 : (0 <= (i + j ))) (PreH25 : ((i + j ) <= haystack_len)) (PreH26 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix ) + 1 ) ))) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (0 <= (j + ((i - suffix ) + 1 ) )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "needle_suffix" ) )) # UChar  |-> (Znth suffix needle0 0))
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (suffix + 1 ))) (PreH16 : ((suffix + 1 ) <= i)) (PreH17 : (i <= needle_len)) (PreH18 : (0 <= j)) (PreH19 : (j <= (haystack_len - needle_len ))) (PreH20 : (0 <= ((suffix + j ) + 1 ))) (PreH21 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH22 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= ((suffix + 1 ) + j ))) (PreH24 : (0 <= (i + j ))) (PreH25 : ((i + j ) <= haystack_len)) (PreH26 : (((suffix + 1 ) + j ) <= haystack_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix ) + 1 ) ))) X ) ”
  &&  emp
).

Definition two_way_short_needle_entail_wit_14_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (needle_len > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < needle_len)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (0 < needle_len)) (PreH8 : (needle_len <= 32)) (PreH9 : (0 < haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (suffix + 1 ))) (PreH16 : ((suffix + 1 ) <= i)) (PreH17 : (i <= needle_len)) (PreH18 : (0 <= j)) (PreH19 : (j <= (haystack_len - needle_len ))) (PreH20 : (0 <= ((suffix + j ) + 1 ))) (PreH21 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH22 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH23 : (0 <= ((suffix + 1 ) + j ))) (PreH24 : (0 <= (i + j ))) (PreH25 : ((i + j ) <= haystack_len)) (PreH26 : (((suffix + 1 ) + j ) <= haystack_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix ) + 1 ) ))) X )
.

Definition two_way_short_needle_return_wit_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X ) ”
  &&  emp
).

Definition two_way_short_needle_return_wit_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X )
.

Definition two_way_short_needle_return_wit_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (0 <= j)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (0 <= j)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X ) ”
  &&  emp
).

Definition two_way_short_needle_return_wit_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (0 <= j)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X )
.

Definition two_way_short_needle_return_wit_3 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : (i = (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : (i = (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X ) ”
  &&  emp
).

Definition two_way_short_needle_return_wit_3_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : (i = (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= (suffix + 1 ))) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X )
.

Definition two_way_short_needle_return_wit_4 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((j + 1 ) > (haystack_len - needle_len ))) (PreH2 : ((Znth suffix needle0 0) <> phay_ch)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= ((suffix + j ) + 1 ))) (PreH17 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH18 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((j + 1 ) > (haystack_len - needle_len ))) (PreH2 : ((Znth suffix needle0 0) <> phay_ch)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= ((suffix + j ) + 1 ))) (PreH17 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH18 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X ) ”
  &&  emp
).

Definition two_way_short_needle_return_wit_4_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((j + 1 ) > (haystack_len - needle_len ))) (PreH2 : ((Znth suffix needle0 0) <> phay_ch)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= ((suffix + j ) + 1 ))) (PreH17 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH18 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X )
.

Definition two_way_short_needle_return_wit_5 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) < (memory + 1 ))) (PreH2 : (memory >= (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) < (memory + 1 ))) (PreH2 : (memory >= (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X ) ”
  &&  emp
).

Definition two_way_short_needle_return_wit_5_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) < (memory + 1 ))) (PreH2 : (memory >= (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= memory)) (PreH17 : (memory < needle_len)) (PreH18 : (0 <= (i + 1 ))) (PreH19 : ((i + 1 ) <= suffix)),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X )
.

Definition two_way_short_needle_partial_solve_wit_1_pure :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z)  (PreH1 : (haystack_len = hn)) (PreH2 : (needle_len = nn)) (PreH3 : (0 < needle_len)) (PreH4 : (needle_len <= 32)) (PreH5 : (0 < haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  ((( &( "suffix" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) (@option Z)) ((critical_factorization_prog (needle0))) ((two_way_generic_after_factorization (hay0) (needle0)))) X ) ”
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z)  (PreH1 : (needle_len <= INT_MAX)) (PreH2 : (needle_len >= INT_MIN)) (PreH3 : (haystack_len >= INT_MIN)) (PreH4 : (haystack_len = hn)) (PreH5 : (needle_len = nn)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  ((( &( "suffix" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) (@option Z)) ((critical_factorization_prog (needle0))) ((two_way_generic_after_factorization (hay0) (needle0)))) X ) ”
).

Definition two_way_short_needle_partial_solve_wit_1_pure_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z)  (PreH1 : (needle_len <= INT_MAX)) (PreH2 : (needle_len >= INT_MIN)) (PreH3 : (haystack_len >= INT_MIN)) (PreH4 : (haystack_len = hn)) (PreH5 : (needle_len = nn)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  ((( &( "suffix" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) (@option Z)) ((critical_factorization_prog (needle0))) ((two_way_generic_after_factorization (hay0) (needle0)))) X ) ”
.

Definition two_way_short_needle_partial_solve_wit_1_aux :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z)  (PreH1 : (haystack_len = hn)) (PreH2 : (needle_len = nn)) (PreH3 : (0 < needle_len)) (PreH4 : (needle_len <= 32)) (PreH5 : (0 < haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) (@option Z)) ((critical_factorization_prog (needle0))) ((two_way_generic_after_factorization (hay0) (needle0)))) X ) ”
  &&  “ (needle_len = needle_len) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X ) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_short_needle_partial_solve_wit_1 := two_way_short_needle_partial_solve_wit_1_pure -> two_way_short_needle_partial_solve_wit_1_aux.

Definition two_way_short_needle_partial_solve_wit_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH2 : (0 < mp)) (PreH3 : (mp <= needle_len)) (PreH4 : (0 <= retval)) (PreH5 : (retval < needle_len)) (PreH6 : ((mp + retval ) <= needle_len)) (PreH7 : (haystack_len = hn)) (PreH8 : (needle_len = nn)) (PreH9 : (0 < needle_len)) (PreH10 : (needle_len <= 32)) (PreH11 : (0 < haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack > 0)) (PreH15 : (needle > 0)) (PreH16 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (needle = (needle + (0 * sizeof(UCHAR) ) )) ”
  &&  “ ((needle + (mp * sizeof(UCHAR))) = (needle + (mp * sizeof(UCHAR) ) )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= mp) ”
  &&  “ (0 <= retval) ”
  &&  “ ((0 + retval ) <= needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  “ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X ) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_short_needle_partial_solve_wit_3 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (i < needle_len)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)) (PreH17 : (suffix <= i)) (PreH18 : (memory <= i)) (PreH19 : (i <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (i < needle_len) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (suffix <= i) ”
  &&  “ (memory <= i) ”
  &&  “ (i <= needle_len) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i needle0 0))
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_short_needle_partial_solve_wit_4 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (i < needle_len)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)) (PreH17 : (suffix <= i)) (PreH18 : (memory <= i)) (PreH19 : (i <= needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (i < needle_len) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (suffix <= i) ”
  &&  “ (memory <= i) ”
  &&  “ (i <= needle_len) ”
  &&  (((haystack + ((i + j ) * sizeof(UCHAR)))) # UChar  |-> (Znth (i + j ) hay0 0))
  **  (UCharArray.missing_i haystack (i + j ) 0 haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
.

Definition two_way_short_needle_partial_solve_wit_5 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory < (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)) (PreH17 : (0 <= (i + 1 ))) (PreH18 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (memory < (i + 1 )) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= suffix) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i needle0 0))
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_short_needle_partial_solve_wit_6 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory < (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= memory)) (PreH16 : (memory < needle_len)) (PreH17 : (0 <= (i + 1 ))) (PreH18 : ((i + 1 ) <= suffix)),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (memory < (i + 1 )) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= suffix) ”
  &&  (((haystack + ((i + j ) * sizeof(UCHAR)))) # UChar  |-> (Znth (i + j ) hay0 0))
  **  (UCharArray.missing_i haystack (i + j ) 0 haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
.

Definition two_way_short_needle_partial_solve_wit_7 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (memcmp_result needle0 0 mp retval retval_2 )) (PreH3 : (INT_MIN <= retval_2)) (PreH4 : (retval_2 <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH6 : (0 < mp)) (PreH7 : (mp <= needle_len)) (PreH8 : (0 <= retval)) (PreH9 : (retval < needle_len)) (PreH10 : ((mp + retval ) <= needle_len)) (PreH11 : (haystack_len = hn)) (PreH12 : (needle_len = nn)) (PreH13 : (0 < needle_len)) (PreH14 : (needle_len <= 32)) (PreH15 : (0 < haystack_len)) (PreH16 : (haystack_len <= INT_MAX)) (PreH17 : (needle_len <= haystack_len)) (PreH18 : (haystack > 0)) (PreH19 : (needle > 0)) (PreH20 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (retval_2 <> 0) ”
  &&  “ (memcmp_result needle0 0 mp retval retval_2 ) ”
  &&  “ (INT_MIN <= retval_2) ”
  &&  “ (retval_2 <= INT_MAX) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  “ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X ) ”
  &&  (((needle + (retval * sizeof(UCHAR)))) # UChar  |-> (Znth retval needle0 0))
  **  (UCharArray.missing_i needle retval 0 needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_short_needle_partial_solve_wit_8 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (j: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (0 <= j)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (j <= (haystack_len - needle_len )) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (0 <= j) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  (((haystack + ((suffix + j ) * sizeof(UCHAR)))) # UChar  |-> (Znth (suffix + j ) hay0 0))
  **  (UCharArray.missing_i haystack (suffix + j ) 0 haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
.

Definition two_way_short_needle_partial_solve_wit_9 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (phay_ch: Z) (j: Z) (suffix: Z)  (PreH1 : ((j + 1 ) <= (haystack_len - needle_len ))) (PreH2 : ((Znth suffix needle0 0) <> phay_ch)) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (0 < needle_len)) (PreH7 : (needle_len <= 32)) (PreH8 : (0 < haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= ((suffix + j ) + 1 ))) (PreH17 : (((suffix + j ) + 1 ) <= haystack_len)) (PreH18 : (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0)))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + 1 ) <= (haystack_len - needle_len )) ”
  &&  “ ((Znth suffix needle0 0) <> phay_ch) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (mp) (j)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= ((suffix + j ) + 1 )) ”
  &&  “ (((suffix + j ) + 1 ) <= haystack_len) ”
  &&  “ (phay_ch = ((@Znth Z) ((suffix + j )) (hay0) (0))) ”
  &&  (((haystack + (((suffix + j ) + 1 ) * sizeof(UCHAR)))) # UChar  |-> (Znth ((suffix + j ) + 1 ) hay0 0))
  **  (UCharArray.missing_i haystack ((suffix + j ) + 1 ) 0 haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
.

Definition two_way_short_needle_partial_solve_wit_10 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i < needle_len)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : (0 <= (suffix + 1 ))) (PreH14 : ((suffix + 1 ) <= i)) (PreH15 : (i <= needle_len)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 <= ((suffix + j ) + 1 ))) (PreH19 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH20 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH21 : (0 <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= (i + j ))) (PreH23 : ((i + j ) <= haystack_len)) (PreH24 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (i < needle_len) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= (suffix + 1 )) ”
  &&  “ ((suffix + 1 ) <= i) ”
  &&  “ (i <= needle_len) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= ((suffix + j ) + 1 )) ”
  &&  “ (((suffix + j ) + 1 ) <= (i + j )) ”
  &&  “ (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j )) ”
  &&  “ (0 <= ((suffix + 1 ) + j )) ”
  &&  “ (0 <= (i + j )) ”
  &&  “ ((i + j ) <= haystack_len) ”
  &&  “ (((suffix + 1 ) + j ) <= haystack_len) ”
  &&  (((haystack + ((i + j ) * sizeof(UCHAR)))) # UChar  |-> (Znth (i + j ) hay0 0))
  **  (UCharArray.missing_i haystack (i + j ) 0 haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
.

Definition two_way_short_needle_partial_solve_wit_11 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i < needle_len)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : (0 <= (suffix + 1 ))) (PreH14 : ((suffix + 1 ) <= i)) (PreH15 : (i <= needle_len)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 <= ((suffix + j ) + 1 ))) (PreH19 : (((suffix + j ) + 1 ) <= (i + j ))) (PreH20 : (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j ))) (PreH21 : (0 <= ((suffix + 1 ) + j ))) (PreH22 : (0 <= (i + j ))) (PreH23 : ((i + j ) <= haystack_len)) (PreH24 : (((suffix + 1 ) + j ) <= haystack_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (i < needle_len) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (mp) (j) (i)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= (suffix + 1 )) ”
  &&  “ ((suffix + 1 ) <= i) ”
  &&  “ (i <= needle_len) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= ((suffix + j ) + 1 )) ”
  &&  “ (((suffix + j ) + 1 ) <= (i + j )) ”
  &&  “ (((suffix + j ) + 1 ) <= ((suffix + 1 ) + j )) ”
  &&  “ (0 <= ((suffix + 1 ) + j )) ”
  &&  “ (0 <= (i + j )) ”
  &&  “ ((i + j ) <= haystack_len) ”
  &&  “ (((suffix + 1 ) + j ) <= haystack_len) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i needle0 0))
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_short_needle_partial_solve_wit_12 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= (suffix + 1 ))) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (i <> (-1)) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (suffix + 1 )) ”
  &&  “ (0 <= ((i + 1 ) + j )) ”
  &&  “ (((i + 1 ) + j ) <= haystack_len) ”
  &&  (((haystack + ((i + j ) * sizeof(UCHAR)))) # UChar  |-> (Znth (i + j ) hay0 0))
  **  (UCharArray.missing_i haystack (i + j ) 0 haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
.

Definition two_way_short_needle_partial_solve_wit_13 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (i: Z) (j: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (0 < needle_len)) (PreH6 : (needle_len <= 32)) (PreH7 : (0 < haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= (suffix + 1 ))) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (i <> (-1)) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (mp) (j) (0) (i)) X ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (suffix + 1 )) ”
  &&  “ (0 <= ((i + 1 ) + j )) ”
  &&  “ (((i + 1 ) + j ) <= haystack_len) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i needle0 0))
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
.

(*----- Function two_way_long_needle -----*)

Definition two_way_long_needle_safety_wit_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (retval) (mp)) )) (PreH3 : (0 < mp)) (PreH4 : (mp <= needle_len)) (PreH5 : (0 <= retval)) (PreH6 : (retval < needle_len)) (PreH7 : ((mp + retval ) <= needle_len)) (PreH8 : (haystack_len = hn)) (PreH9 : (needle_len = nn)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (haystack > 0)) (PreH14 : (needle > 0)) (PreH15 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.undef_full ( &( "shift_table" ) ) 256 )
  **  ((( &( "suffix" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (32 < needle_len)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= INT_MAX)) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= 256)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : ((mp + suffix ) <= needle_len)),
  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.seg ( &( "shift_table" ) ) 0 i ((@repeat_Z Z) (needle_len) (i)) )
  **  (IntArray.undef_seg ( &( "shift_table" ) ) i 256 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (8 <= 31) ”
  &&  “ (0 <= 8) ”
.

Definition two_way_long_needle_safety_wit_3 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (32 < needle_len)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= INT_MAX)) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= 256)) (PreH10 : (0 < mp)) (PreH11 : (mp <= needle_len)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : ((mp + suffix ) <= needle_len)),
  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.seg ( &( "shift_table" ) ) 0 i ((@repeat_Z Z) (needle_len) (i)) )
  **  (IntArray.undef_seg ( &( "shift_table" ) ) i 256 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition two_way_long_needle_safety_wit_4 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (suffix: Z) (i: Z)  (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= 256)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : ((mp + suffix ) <= needle_len)),
  (IntArray.seg ( &( "shift_table" ) ) 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (needle_len) (i))) (((@cons Z) (needle_len) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "shift_table" ) ) (i + 1 ) 256 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_long_needle_safety_wit_5 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (suffix: Z) (i: Z)  (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= 256)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : ((mp + suffix ) <= needle_len)),
  (IntArray.seg ( &( "shift_table" ) ) 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (needle_len) (i))) (((@cons Z) (needle_len) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "shift_table" ) ) (i + 1 ) 256 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_6 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 0 table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : ((mp + suffix ) <= needle_len)),
  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_7 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 i table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i < needle_len)) (PreH11 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH12 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (i) (needle0) (0)))
|--
  “ (((needle_len - i ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((needle_len - i ) - 1 )) ”
.

Definition two_way_long_needle_safety_wit_8 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 i table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i < needle_len)) (PreH11 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH12 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (i) (needle0) (0)))
|--
  “ ((needle_len - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - i )) ”
.

Definition two_way_long_needle_safety_wit_9 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 i table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i < needle_len)) (PreH11 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH12 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (i) (needle0) (0)))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_10 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 i table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i < needle_len)) (PreH11 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH12 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 ((@replace_Znth Z) (((@Znth Z) (i) (needle0) (0))) (((needle_len - i ) - 1 )) (table)) )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_long_needle_safety_wit_11 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 i table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i < needle_len)) (PreH11 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH12 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 ((@replace_Znth Z) (((@Znth Z) (i) (needle0) (0))) (((needle_len - i ) - 1 )) (table)) )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_12 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (memcmp_result needle0 0 mp suffix retval )) (PreH2 : (INT_MIN <= retval)) (PreH3 : (retval <= INT_MAX)) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (0 < mp)) (PreH13 : (mp <= needle_len)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : ((mp + suffix ) <= needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_13 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (memcmp_result needle0 0 mp suffix retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH6 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  ((( &( "memory" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_14 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (memcmp_result needle0 0 mp suffix retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH6 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "memory" ) )) # Int  |-> 0)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_15 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= haystack_len)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 <= memory)) (PreH18 : (memory < needle_len)),
  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((haystack_len - needle_len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (haystack_len - needle_len )) ”
.

Definition two_way_long_needle_safety_wit_16 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 <= ((j + needle_len ) - 1 ))) (PreH14 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH15 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH16 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)),
  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (((j + needle_len ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((j + needle_len ) - 1 )) ”
.

Definition two_way_long_needle_safety_wit_17 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 <= ((j + needle_len ) - 1 ))) (PreH14 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH15 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH16 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)),
  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + needle_len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + needle_len )) ”
.

Definition two_way_long_needle_safety_wit_18 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 <= ((j + needle_len ) - 1 ))) (PreH14 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH15 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH16 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)),
  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_19 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 <= ((j + needle_len ) - 1 ))) (PreH14 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH15 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH16 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # Int  |-> (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_20 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) < mp)) (PreH2 : (memory <> 0)) (PreH3 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= ((j + needle_len ) - 1 ))) (PreH17 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH18 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH19 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH20 : (0 < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : (0 <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : (0 <= memory)) (PreH25 : (memory < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # Int  |-> (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((needle_len - mp ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - mp )) ”
.

Definition two_way_long_needle_safety_wit_21 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (valid_skip hay0 needle0 j shift )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < shift)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)),
  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_22 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (valid_skip hay0 needle0 j shift )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < shift)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)),
  ((( &( "memory" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + shift ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + shift )) ”
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (valid_skip hay0 needle0 j shift )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < shift)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)),
  ((( &( "memory" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + shift ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + shift )) ”
).

Definition two_way_long_needle_safety_wit_22_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (valid_skip hay0 needle0 j shift )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < shift)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)),
  ((( &( "memory" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + shift ) <= INT_MAX) ”
.

Definition two_way_long_needle_safety_wit_22_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (valid_skip hay0 needle0 j shift )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < shift)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)),
  ((( &( "memory" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((INT_MIN) <= (j + shift )) ”
.

Definition two_way_long_needle_safety_wit_23 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : (suffix > memory)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift = 0)) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)),
  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (suffix * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> suffix)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((suffix + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (suffix + j )) ”
.

Definition two_way_long_needle_safety_wit_24 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : (suffix <= memory)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift = 0)) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)),
  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (memory * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> memory)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((memory + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (memory + j )) ”
.

Definition two_way_long_needle_safety_wit_25 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (matched_range hay0 needle0 j suffix i )) (PreH6 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (0 <= memory)) (PreH20 : (memory < needle_len)) (PreH21 : (suffix <= i)) (PreH22 : (memory <= i)) (PreH23 : (i <= (needle_len - 1 ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((needle_len - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - 1 )) ”
.

Definition two_way_long_needle_safety_wit_26 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (matched_range hay0 needle0 j suffix i )) (PreH6 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (0 <= memory)) (PreH20 : (memory < needle_len)) (PreH21 : (suffix <= i)) (PreH22 : (memory <= i)) (PreH23 : (i <= (needle_len - 1 ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_27 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_28 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_29 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_long_needle_safety_wit_30 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_31 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((needle_len - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - 1 )) ”
.

Definition two_way_long_needle_safety_wit_32 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (i >= (needle_len - 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (matched_range hay0 needle0 j suffix i )) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (suffix <= i)) (PreH23 : (memory <= i)) (PreH24 : (i <= (needle_len - 1 ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((needle_len - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - 1 )) ”
.

Definition two_way_long_needle_safety_wit_33 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (i >= (needle_len - 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (matched_range hay0 needle0 j suffix i )) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (suffix <= i)) (PreH23 : (memory <= i)) (PreH24 : (i <= (needle_len - 1 ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_34 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_35 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ False ”
.

Definition two_way_long_needle_safety_wit_36 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j suffix i )) (PreH9 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH10 : (shift_table_sound hay0 needle0 table )) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= haystack_len)) (PreH15 : (haystack_len <= INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : (suffix <= i)) (PreH25 : (memory <= i)) (PreH26 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ False ”
.

Definition two_way_long_needle_safety_wit_37 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((suffix - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (suffix - 1 )) ”
.

Definition two_way_long_needle_safety_wit_38 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_39 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  ((( &( "i" ) )) # Int  |-> (suffix - 1 ))
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (((suffix - 1 ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((suffix - 1 ) + j )) ”
.

Definition two_way_long_needle_safety_wit_40 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)) (PreH20 : (0 <= (i + 1 ))) (PreH21 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_long_needle_safety_wit_41 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)) (PreH20 : (0 <= (i + 1 ))) (PreH21 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_42 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_43 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_44 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition two_way_long_needle_safety_wit_45 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_46 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((memory + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (memory + 1 )) ”
.

Definition two_way_long_needle_safety_wit_47 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory >= (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (0 <= memory)) (PreH20 : (memory < needle_len)) (PreH21 : (0 <= (i + 1 ))) (PreH22 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((memory + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (memory + 1 )) ”
.

Definition two_way_long_needle_safety_wit_48 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_long_needle_safety_wit_49 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory >= (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (0 <= memory)) (PreH20 : (memory < needle_len)) (PreH21 : (0 <= (i + 1 ))) (PreH22 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_long_needle_safety_wit_50 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory >= (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (0 <= memory)) (PreH20 : (memory < needle_len)) (PreH21 : (0 <= (i + 1 ))) (PreH22 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_51 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_52 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory >= (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (0 <= memory)) (PreH20 : (memory < needle_len)) (PreH21 : (0 <= (i + 1 ))) (PreH22 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_53 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_54 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : (memory >= (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ False ”
.

Definition two_way_long_needle_safety_wit_55 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) < (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (0 <= (i + 1 ))) (PreH24 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ False ”
.

Definition two_way_long_needle_safety_wit_56 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (0 <= (i + 1 ))) (PreH24 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((j + mp ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + mp )) ”
.

Definition two_way_long_needle_safety_wit_57 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (0 <= (i + 1 ))) (PreH24 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> (j + mp ))
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((needle_len - mp ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - mp )) ”
.

Definition two_way_long_needle_safety_wit_58 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j suffix i )) (PreH9 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH10 : (shift_table_sound hay0 needle0 table )) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= haystack_len)) (PreH15 : (haystack_len <= INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : (suffix <= i)) (PreH25 : (memory <= i)) (PreH26 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((j + ((i - suffix ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + ((i - suffix ) + 1 ) )) ”
.

Definition two_way_long_needle_safety_wit_59 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j suffix i )) (PreH9 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH10 : (shift_table_sound hay0 needle0 table )) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= haystack_len)) (PreH15 : (haystack_len <= INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : (suffix <= i)) (PreH25 : (memory <= i)) (PreH26 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (((i - suffix ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - suffix ) + 1 )) ”
.

Definition two_way_long_needle_safety_wit_60 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j suffix i )) (PreH9 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH10 : (shift_table_sound hay0 needle0 table )) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= haystack_len)) (PreH15 : (haystack_len <= INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : (suffix <= i)) (PreH25 : (memory <= i)) (PreH26 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((i - suffix ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - suffix )) ”
.

Definition two_way_long_needle_safety_wit_61 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j suffix i )) (PreH9 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH10 : (shift_table_sound hay0 needle0 table )) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= haystack_len)) (PreH15 : (haystack_len <= INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : (suffix <= i)) (PreH25 : (memory <= i)) (PreH26 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_62 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j suffix i )) (PreH9 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH10 : (shift_table_sound hay0 needle0 table )) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= haystack_len)) (PreH15 : (haystack_len <= INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : (suffix <= i)) (PreH25 : (memory <= i)) (PreH26 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "memory" ) )) # Int  |-> memory)
  **  ((( &( "j" ) )) # Int  |-> (j + ((i - suffix ) + 1 ) ))
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_63 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (memcmp_result needle0 0 mp suffix retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH6 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((needle_len - suffix ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - suffix )) ”
.

Definition two_way_long_needle_safety_wit_64 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix > (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((suffix + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (suffix + 1 )) ”
.

Definition two_way_long_needle_safety_wit_65 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix > (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_66 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (((needle_len - suffix ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((needle_len - suffix ) + 1 )) ”
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (((needle_len - suffix ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((needle_len - suffix ) + 1 )) ”
).

Definition two_way_long_needle_safety_wit_66_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (((needle_len - suffix ) + 1 ) <= INT_MAX) ”
.

Definition two_way_long_needle_safety_wit_66_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((INT_MIN) <= ((needle_len - suffix ) + 1 )) ”
.

Definition two_way_long_needle_safety_wit_67 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((needle_len - suffix ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - suffix )) ”
.

Definition two_way_long_needle_safety_wit_68 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_69 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix > (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> (suffix + 1 ))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_70 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((( &( "shift" ) )) # Int  |->_)
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> ((needle_len - suffix ) + 1 ))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_71 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (shift_table_sound hay0 needle0 table )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= haystack_len)) (PreH10 : (0 < suffix)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : (0 < period)) (PreH14 : (period <= needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((haystack_len - needle_len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (haystack_len - needle_len )) ”
.

Definition two_way_long_needle_safety_wit_72 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (shift_table_sound hay0 needle0 table )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= (haystack_len - needle_len ))) (PreH10 : (0 <= ((j + needle_len ) - 1 ))) (PreH11 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH12 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH13 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 < period)) (PreH18 : (period <= needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (((j + needle_len ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((j + needle_len ) - 1 )) ”
.

Definition two_way_long_needle_safety_wit_73 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (shift_table_sound hay0 needle0 table )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= (haystack_len - needle_len ))) (PreH10 : (0 <= ((j + needle_len ) - 1 ))) (PreH11 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH12 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH13 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 < period)) (PreH18 : (period <= needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + needle_len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + needle_len )) ”
.

Definition two_way_long_needle_safety_wit_74 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (shift_table_sound hay0 needle0 table )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= (haystack_len - needle_len ))) (PreH10 : (0 <= ((j + needle_len ) - 1 ))) (PreH11 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH12 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH13 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 < period)) (PreH18 : (period <= needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_75 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (shift_table_sound hay0 needle0 table )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= (haystack_len - needle_len ))) (PreH10 : (0 <= ((j + needle_len ) - 1 ))) (PreH11 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH12 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH13 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 < period)) (PreH18 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "shift" ) )) # Int  |-> (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_76 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (valid_skip hay0 needle0 j shift )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < shift)) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + shift ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + shift )) ”
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (valid_skip hay0 needle0 j shift )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < shift)) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + shift ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + shift )) ”
).

Definition two_way_long_needle_safety_wit_76_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (valid_skip hay0 needle0 j shift )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < shift)) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((j + shift ) <= INT_MAX) ”
.

Definition two_way_long_needle_safety_wit_76_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (valid_skip hay0 needle0 j shift )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < shift)) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((INT_MIN) <= (j + shift )) ”
.

Definition two_way_long_needle_safety_wit_77 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (shift = 0)) (PreH3 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (suffix * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> suffix)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((suffix + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (suffix + j )) ”
.

Definition two_way_long_needle_safety_wit_78 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH2 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (suffix <= i)) (PreH15 : (i <= (needle_len - 1 ))) (PreH16 : (0 <= (i + j ))) (PreH17 : ((i + j ) < haystack_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((needle_len - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - 1 )) ”
.

Definition two_way_long_needle_safety_wit_79 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH2 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (suffix <= i)) (PreH15 : (i <= (needle_len - 1 ))) (PreH16 : (0 <= (i + j ))) (PreH17 : ((i + j ) < haystack_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_80 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_81 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_82 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition two_way_long_needle_safety_wit_83 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_84 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((needle_len - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - 1 )) ”
.

Definition two_way_long_needle_safety_wit_85 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i >= (needle_len - 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH3 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (suffix <= i)) (PreH16 : (i <= (needle_len - 1 ))) (PreH17 : (0 <= (i + j ))) (PreH18 : ((i + j ) < haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((needle_len - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (needle_len - 1 )) ”
.

Definition two_way_long_needle_safety_wit_86 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i >= (needle_len - 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH3 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (suffix <= i)) (PreH16 : (i <= (needle_len - 1 ))) (PreH17 : (0 <= (i + j ))) (PreH18 : ((i + j ) < haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_87 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_88 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ False ”
.

Definition two_way_long_needle_safety_wit_89 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH5 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (suffix <= i)) (PreH18 : (i <= (needle_len - 1 ))) (PreH19 : (0 <= (i + j ))) (PreH20 : ((i + j ) < haystack_len)) (PreH21 : (0 < period)) (PreH22 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ False ”
.

Definition two_way_long_needle_safety_wit_90 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((suffix - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (suffix - 1 )) ”
.

Definition two_way_long_needle_safety_wit_91 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_92 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> (suffix - 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (((suffix - 1 ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((suffix - 1 ) + j )) ”
.

Definition two_way_long_needle_safety_wit_93 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH2 : (shift_table_sound hay0 needle0 table )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= (haystack_len - needle_len ))) (PreH10 : (0 < suffix)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : (0 <= (i + 1 ))) (PreH14 : ((i + 1 ) <= suffix)) (PreH15 : (0 <= ((i + 1 ) + j ))) (PreH16 : (((i + 1 ) + j ) <= haystack_len)) (PreH17 : (0 < period)) (PreH18 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition two_way_long_needle_safety_wit_94 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH2 : (shift_table_sound hay0 needle0 table )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= (haystack_len - needle_len ))) (PreH10 : (0 < suffix)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : (0 <= (i + 1 ))) (PreH14 : ((i + 1 ) <= suffix)) (PreH15 : (0 <= ((i + 1 ) + j ))) (PreH16 : (((i + 1 ) + j ) <= haystack_len)) (PreH17 : (0 < period)) (PreH18 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_95 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_96 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_97 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition two_way_long_needle_safety_wit_98 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_99 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition two_way_long_needle_safety_wit_100 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (i + 1 ))) (PreH15 : ((i + 1 ) <= suffix)) (PreH16 : (0 <= ((i + 1 ) + j ))) (PreH17 : (((i + 1 ) + j ) <= haystack_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition two_way_long_needle_safety_wit_101 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (i + 1 ))) (PreH15 : ((i + 1 ) <= suffix)) (PreH16 : (0 <= ((i + 1 ) + j ))) (PreH17 : (((i + 1 ) + j ) <= haystack_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_102 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_103 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : (i = (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ False ”
.

Definition two_way_long_needle_safety_wit_104 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i <> (-1))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= suffix)) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ False ”
.

Definition two_way_long_needle_safety_wit_105 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i <> (-1))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= suffix)) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((j + period ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + period )) ”
.

Definition two_way_long_needle_safety_wit_106 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH5 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (suffix <= i)) (PreH18 : (i <= (needle_len - 1 ))) (PreH19 : (0 <= (i + j ))) (PreH20 : ((i + j ) < haystack_len)) (PreH21 : (0 < period)) (PreH22 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((j + ((i - suffix ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + ((i - suffix ) + 1 ) )) ”
.

Definition two_way_long_needle_safety_wit_107 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH5 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (suffix <= i)) (PreH18 : (i <= (needle_len - 1 ))) (PreH19 : (0 <= (i + j ))) (PreH20 : ((i + j ) < haystack_len)) (PreH21 : (0 < period)) (PreH22 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (((i - suffix ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - suffix ) + 1 )) ”
.

Definition two_way_long_needle_safety_wit_108 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH5 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (suffix <= i)) (PreH18 : (i <= (needle_len - 1 ))) (PreH19 : (0 <= (i + j ))) (PreH20 : ((i + j ) < haystack_len)) (PreH21 : (0 < period)) (PreH22 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ ((i - suffix ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - suffix )) ”
.

Definition two_way_long_needle_safety_wit_109 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH5 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (suffix <= i)) (PreH18 : (i <= (needle_len - 1 ))) (PreH19 : (0 <= (i + j ))) (PreH20 : ((i + j ) < haystack_len)) (PreH21 : (0 < period)) (PreH22 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition two_way_long_needle_safety_wit_110 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= haystack_len)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |-> mp)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_safety_wit_111 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 < period)) (PreH15 : (period <= needle_len)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "period" ) )) # Int  |-> period)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition two_way_long_needle_entail_wit_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (retval) (mp)) )) (PreH3 : (0 < mp)) (PreH4 : (mp <= needle_len)) (PreH5 : (0 <= retval)) (PreH6 : (retval < needle_len)) (PreH7 : ((mp + retval ) <= needle_len)) (PreH8 : (haystack_len = hn)) (PreH9 : (needle_len = nn)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (haystack > 0)) (PreH14 : (needle > 0)) (PreH15 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.undef_full ( &( "shift_table" ) ) 256 )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (retval) (mp)) ) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 256) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (IntArray.seg ( &( "shift_table" ) ) 0 0 ((@repeat_Z Z) (needle_len) (0)) )
  **  (IntArray.undef_seg ( &( "shift_table" ) ) 0 256 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (retval) (mp)) )) (PreH3 : (0 < mp)) (PreH4 : (mp <= needle_len)) (PreH5 : (0 <= retval)) (PreH6 : (retval < needle_len)) (PreH7 : ((mp + retval ) <= needle_len)) (PreH8 : (haystack_len = hn)) (PreH9 : (needle_len = nn)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (haystack > 0)) (PreH14 : (needle > 0)) (PreH15 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  TT && emp 
|--
  “ (((@repeat_Z Z) (nn) (0)) = (@nil Z)) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (retval: Z) (mp: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (retval) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (retval) (mp)) )) (PreH3 : (0 < mp)) (PreH4 : (mp <= needle_len)) (PreH5 : (0 <= retval)) (PreH6 : (retval < needle_len)) (PreH7 : ((mp + retval ) <= needle_len)) (PreH8 : (haystack_len = hn)) (PreH9 : (needle_len = nn)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (haystack > 0)) (PreH14 : (needle > 0)) (PreH15 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (((@repeat_Z Z) (nn) (0)) = (@nil Z))
.

Definition two_way_long_needle_entail_wit_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (suffix: Z) (i: Z)  (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= 256)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : ((mp + suffix ) <= needle_len)),
  (IntArray.seg ( &( "shift_table" ) ) 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (needle_len) (i))) (((@cons Z) (needle_len) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "shift_table" ) ) (i + 1 ) 256 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 256) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ ((mp + suffix ) <= needle_len) ”
  &&  (IntArray.seg ( &( "shift_table" ) ) 0 (i + 1 ) ((@repeat_Z Z) (needle_len) ((i + 1 ))) )
  **  (IntArray.undef_seg ( &( "shift_table" ) ) (i + 1 ) 256 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (suffix: Z) (i: Z)  (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= 256)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : ((mp + suffix ) <= needle_len)),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (needle_len) (i))) (((@cons Z) (needle_len) ((@nil Z))))) = ((@repeat_Z Z) (needle_len) ((i + 1 )))) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (suffix: Z) (i: Z)  (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= 256)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : ((mp + suffix ) <= needle_len)),
  (((@app Z) (((@repeat_Z Z) (needle_len) (i))) (((@cons Z) (needle_len) ((@nil Z))))) = ((@repeat_Z Z) (needle_len) ((i + 1 ))))
.

Definition two_way_long_needle_entail_wit_3 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (suffix: Z) (i: Z)  (PreH1 : (i >= (Z.shiftl 1 8))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= 256)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : ((mp + suffix ) <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg ( &( "shift_table" ) ) 0 i ((@repeat_Z Z) (needle_len) (i)) )
  **  (IntArray.undef_seg ( &( "shift_table" ) ) i 256 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (shift_table_build_prefix needle0 0 table ) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ ((mp + suffix ) <= needle_len) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (suffix: Z) (i: Z)  (PreH1 : (i >= (Z.shiftl 1 8))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= 256)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : ((mp + suffix ) <= needle_len)),
  TT && emp 
|--
  “ (shift_table_build_prefix needle0 0 ((@repeat_Z Z) (needle_len) (i)) ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_3_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (suffix: Z) (i: Z)  (PreH1 : (i >= (Z.shiftl 1 8))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= 256)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : ((mp + suffix ) <= needle_len)),
  (shift_table_build_prefix needle0 0 ((@repeat_Z Z) (needle_len) (i)) )
.

Definition two_way_long_needle_entail_wit_4 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 0 table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : ((mp + suffix ) <= needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (shift_table_build_prefix needle0 0 table_2 ) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= needle_len) ”
  &&  “ (0 <= ((@Znth Z) (0) (needle0) (0))) ”
  &&  “ (((@Znth Z) (0) (needle0) (0)) < 256) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ ((mp + suffix ) <= needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 0 table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : ((mp + suffix ) <= needle_len)),
  TT && emp 
|--
  “ (((@Znth Z) (0) (needle0) (0)) < 256) ”
  &&  “ (0 <= ((@Znth Z) (0) (needle0) (0))) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_4_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 0 table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : ((mp + suffix ) <= needle_len)),
  (((@Znth Z) (0) (needle0) (0)) < 256)
.

Definition two_way_long_needle_entail_wit_4_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 0 table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : ((mp + suffix ) <= needle_len)),
  (0 <= ((@Znth Z) (0) (needle0) (0)))
.

Definition two_way_long_needle_entail_wit_5 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : (i < needle_len)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (shift_table_build_prefix needle0 i table )) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= needle_len)) (PreH12 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH13 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (shift_table_build_prefix needle0 i table_2 ) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < needle_len) ”
  &&  “ (0 <= ((@Znth Z) (i) (needle0) (0))) ”
  &&  “ (((@Znth Z) (i) (needle0) (0)) < 256) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ ((mp + suffix ) <= needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (i) (needle0) (0)))
.

Definition two_way_long_needle_entail_wit_6 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 i table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i < needle_len)) (PreH11 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH12 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 ((@replace_Znth Z) (((@Znth Z) (i) (needle0) (0))) (((needle_len - i ) - 1 )) (table)) )
  **  (UCharArray.full needle needle_len needle0 )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (shift_table_build_prefix needle0 (i + 1 ) table_2 ) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= needle_len) ”
  &&  “ (0 <= ((@Znth Z) ((i + 1 )) (needle0) (0))) ”
  &&  “ (((@Znth Z) ((i + 1 )) (needle0) (0)) < 256) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ ((mp + suffix ) <= needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 i table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i < needle_len)) (PreH11 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH12 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  TT && emp 
|--
  “ (((@Znth Z) ((i + 1 )) (needle0) (0)) < 256) ”
  &&  “ (0 <= ((@Znth Z) ((i + 1 )) (needle0) (0))) ”
  &&  “ (shift_table_build_prefix needle0 (i + 1 ) ((@replace_Znth Z) (((@Znth Z) (i) (needle0) (0))) (((needle_len - i ) - 1 )) (table)) ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_6_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 i table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i < needle_len)) (PreH11 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH12 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  (((@Znth Z) ((i + 1 )) (needle0) (0)) < 256)
.

Definition two_way_long_needle_entail_wit_6_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 i table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i < needle_len)) (PreH11 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH12 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  (0 <= ((@Znth Z) ((i + 1 )) (needle0) (0)))
.

Definition two_way_long_needle_entail_wit_6_split_goal_3 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 i table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i < needle_len)) (PreH11 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH12 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  (shift_table_build_prefix needle0 (i + 1 ) ((@replace_Znth Z) (((@Znth Z) (i) (needle0) (0))) (((needle_len - i ) - 1 )) (table)) )
.

Definition two_way_long_needle_entail_wit_7 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : (i >= needle_len)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (shift_table_build_prefix needle0 i table )) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= needle_len)) (PreH12 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH13 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ ((mp + suffix ) <= needle_len) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : (i >= needle_len)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (shift_table_build_prefix needle0 i table )) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= needle_len)) (PreH12 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH13 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  TT && emp 
|--
  “ (shift_table_sound hay0 needle0 table ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_7_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : (i >= needle_len)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (shift_table_build_prefix needle0 i table )) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= needle_len)) (PreH12 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH13 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  (shift_table_sound hay0 needle0 table )
.

Definition two_way_long_needle_entail_wit_8 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (memcmp_result needle0 0 mp suffix retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH6 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (0) (0)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 0 mp 0 ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= haystack_len) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (memcmp_result needle0 0 mp suffix retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH6 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  TT && emp 
|--
  “ (periodic_memory_match hay0 needle0 0 mp 0 ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (0) (0)) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_8_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (memcmp_result needle0 0 mp suffix retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH6 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  (periodic_memory_match hay0 needle0 0 mp 0 )
.

Definition two_way_long_needle_entail_wit_8_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (memcmp_result needle0 0 mp suffix retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH6 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  (repetitive_split needle0 suffix mp )
.

Definition two_way_long_needle_entail_wit_8_split_goal_3 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (memcmp_result needle0 0 mp suffix retval )) (PreH3 : (INT_MIN <= retval)) (PreH4 : (retval <= INT_MAX)) (PreH5 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH6 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (0) (0)) X )
.

Definition two_way_long_needle_entail_wit_9 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= haystack_len)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= ((j + needle_len ) - 1 )) ”
  &&  “ (((j + needle_len ) - 1 ) < haystack_len) ”
  &&  “ (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0))) ”
  &&  “ (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= haystack_len)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)),
  TT && emp 
|--
  “ (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256) ”
  &&  “ (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0))) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_9_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= haystack_len)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)),
  (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)
.

Definition two_way_long_needle_entail_wit_9_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= haystack_len)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)),
  (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
.

Definition two_way_long_needle_entail_wit_10_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) < mp)) (PreH2 : (memory <> 0)) (PreH3 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= ((j + needle_len ) - 1 ))) (PreH17 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH18 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH19 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH20 : (0 < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : (0 <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : (0 <= memory)) (PreH25 : (memory < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (valid_skip hay0 needle0 j (needle_len - mp ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < (needle_len - mp )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) < mp)) (PreH2 : (memory <> 0)) (PreH3 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= ((j + needle_len ) - 1 ))) (PreH17 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH18 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH19 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH20 : (0 < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : (0 <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : (0 <= memory)) (PreH25 : (memory < needle_len)),
  TT && emp 
|--
  “ (0 < (needle_len - mp )) ”
  &&  “ (valid_skip hay0 needle0 j (needle_len - mp ) ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_10_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) < mp)) (PreH2 : (memory <> 0)) (PreH3 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= ((j + needle_len ) - 1 ))) (PreH17 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH18 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH19 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH20 : (0 < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : (0 <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : (0 <= memory)) (PreH25 : (memory < needle_len)),
  (0 < (needle_len - mp ))
.

Definition two_way_long_needle_entail_wit_10_1_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) < mp)) (PreH2 : (memory <> 0)) (PreH3 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= ((j + needle_len ) - 1 ))) (PreH17 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH18 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH19 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH20 : (0 < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : (0 <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : (0 <= memory)) (PreH25 : (memory < needle_len)),
  (valid_skip hay0 needle0 j (needle_len - mp ) )
.

Definition two_way_long_needle_entail_wit_10_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory = 0)) (PreH2 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 <= ((j + needle_len ) - 1 ))) (PreH16 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH17 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH18 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH19 : (0 < mp)) (PreH20 : (mp <= needle_len)) (PreH21 : (0 <= suffix)) (PreH22 : (suffix < needle_len)) (PreH23 : (0 <= memory)) (PreH24 : (memory < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (valid_skip hay0 needle0 j (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0)) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory = 0)) (PreH2 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 <= ((j + needle_len ) - 1 ))) (PreH16 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH17 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH18 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH19 : (0 < mp)) (PreH20 : (mp <= needle_len)) (PreH21 : (0 <= suffix)) (PreH22 : (suffix < needle_len)) (PreH23 : (0 <= memory)) (PreH24 : (memory < needle_len)),
  TT && emp 
|--
  “ (valid_skip hay0 needle0 j (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_10_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory = 0)) (PreH2 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 <= ((j + needle_len ) - 1 ))) (PreH16 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH17 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH18 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH19 : (0 < mp)) (PreH20 : (mp <= needle_len)) (PreH21 : (0 <= suffix)) (PreH22 : (suffix < needle_len)) (PreH23 : (0 <= memory)) (PreH24 : (memory < needle_len)),
  (valid_skip hay0 needle0 j (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) )
.

Definition two_way_long_needle_entail_wit_10_3 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) >= mp)) (PreH2 : (memory <> 0)) (PreH3 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= ((j + needle_len ) - 1 ))) (PreH17 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH18 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH19 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH20 : (0 < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : (0 <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : (0 <= memory)) (PreH25 : (memory < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (valid_skip hay0 needle0 j (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0)) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) >= mp)) (PreH2 : (memory <> 0)) (PreH3 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= ((j + needle_len ) - 1 ))) (PreH17 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH18 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH19 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH20 : (0 < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : (0 <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : (0 <= memory)) (PreH25 : (memory < needle_len)),
  TT && emp 
|--
  “ (valid_skip hay0 needle0 j (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_10_3_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) >= mp)) (PreH2 : (memory <> 0)) (PreH3 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 <= ((j + needle_len ) - 1 ))) (PreH17 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH18 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH19 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH20 : (0 < mp)) (PreH21 : (mp <= needle_len)) (PreH22 : (0 <= suffix)) (PreH23 : (suffix < needle_len)) (PreH24 : (0 <= memory)) (PreH25 : (memory < needle_len)),
  (valid_skip hay0 needle0 j (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) )
.

Definition two_way_long_needle_entail_wit_11 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (0 >= (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 <= ((j + needle_len ) - 1 ))) (PreH15 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH16 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH17 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) = 0) ”
  &&  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (0 >= (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 <= ((j + needle_len ) - 1 ))) (PreH15 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH16 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH17 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)),
  TT && emp 
|--
  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) = 0) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_11_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (0 >= (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 <= ((j + needle_len ) - 1 ))) (PreH15 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH16 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH17 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)),
  (match_cond hay0 needle0 j (needle_len - 1 ) )
.

Definition two_way_long_needle_entail_wit_11_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (0 >= (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 <= ((j + needle_len ) - 1 ))) (PreH15 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH16 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH17 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)),
  ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) = 0)
.

Definition two_way_long_needle_entail_wit_12_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : (suffix > memory)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift = 0)) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)),
  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((suffix + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (suffix)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (matched_range hay0 needle0 j suffix suffix ) ”
  &&  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (suffix <= suffix) ”
  &&  “ (memory <= suffix) ”
  &&  “ (suffix <= (needle_len - 1 )) ”
  &&  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((suffix + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : (suffix > memory)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift = 0)) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)),
  TT && emp 
|--
  “ (matched_range hay0 needle0 j suffix suffix ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (suffix)) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_12_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : (suffix > memory)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift = 0)) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)),
  (matched_range hay0 needle0 j suffix suffix )
.

Definition two_way_long_needle_entail_wit_12_1_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : (suffix > memory)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift = 0)) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (suffix)) X )
.

Definition two_way_long_needle_entail_wit_12_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : (suffix <= memory)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift = 0)) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)),
  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((memory + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (memory)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (matched_range hay0 needle0 j suffix memory ) ”
  &&  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (suffix <= memory) ”
  &&  “ (memory <= memory) ”
  &&  “ (memory <= (needle_len - 1 )) ”
  &&  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((memory + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : (suffix <= memory)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift = 0)) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)),
  TT && emp 
|--
  “ (matched_range hay0 needle0 j suffix memory ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (memory)) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_12_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : (suffix <= memory)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift = 0)) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)),
  (matched_range hay0 needle0 j suffix memory )
.

Definition two_way_long_needle_entail_wit_12_2_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : (suffix <= memory)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift = 0)) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (memory)) X )
.

Definition two_way_long_needle_entail_wit_13 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) ((i + 1 ))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (matched_range hay0 needle0 j suffix (i + 1 ) ) ”
  &&  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (suffix <= (i + 1 )) ”
  &&  “ (memory <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (needle_len - 1 )) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + 1 ) + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  TT && emp 
|--
  “ (matched_range hay0 needle0 j suffix (i + 1 ) ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) ((i + 1 ))) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_13_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  (matched_range hay0 needle0 j suffix (i + 1 ) )
.

Definition two_way_long_needle_entail_wit_13_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) ((i + 1 ))) X )
.

Definition two_way_long_needle_entail_wit_14 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix - 1 ) + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((suffix - 1 ))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (matched_range hay0 needle0 j ((suffix - 1 ) + 1 ) needle_len ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (0 <= ((suffix - 1 ) + 1 )) ”
  &&  “ (((suffix - 1 ) + 1 ) <= suffix) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix - 1 ) + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  TT && emp 
|--
  “ (matched_range hay0 needle0 j ((suffix - 1 ) + 1 ) needle_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((suffix - 1 ))) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_14_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  (matched_range hay0 needle0 j ((suffix - 1 ) + 1 ) needle_len )
.

Definition two_way_long_needle_entail_wit_14_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j suffix i )) (PreH8 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (suffix <= i)) (PreH24 : (memory <= i)) (PreH25 : (i <= (needle_len - 1 ))),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((suffix - 1 ))) X )
.

Definition two_way_long_needle_entail_wit_15 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((i - 1 ))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (matched_range hay0 needle0 j ((i - 1 ) + 1 ) needle_len ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= suffix) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i - 1 ) + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  TT && emp 
|--
  “ (matched_range hay0 needle0 j ((i - 1 ) + 1 ) needle_len ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((i - 1 ))) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_15_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  (matched_range hay0 needle0 j ((i - 1 ) + 1 ) needle_len )
.

Definition two_way_long_needle_entail_wit_15_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (memory < (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) ((i - 1 ))) X )
.

Definition two_way_long_needle_entail_wit_16 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) < (memory + 1 ))) (PreH2 : (memory >= (i + 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH4 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH5 : (repetitive_split needle0 suffix mp )) (PreH6 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH7 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (0 <= (i + 1 ))) (PreH23 : ((i + 1 ) <= suffix)),
  ((( &( "pneedle" ) )) # Ptr  |-> (needle + (i * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((i + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (matched_range hay0 needle0 j (i + 1 ) needle_len ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= suffix) ”
  &&  “ ((i + 1 ) < (memory + 1 )) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |->_)
  **  (IntArray.undef_full ( &( "shift_table" ) ) 256 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
.

Definition two_way_long_needle_entail_wit_17_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (0 <= (i + 1 ))) (PreH24 : ((i + 1 ) <= suffix)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + mp )) ((needle_len - mp ))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 (j + mp ) mp (needle_len - mp ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= (j + mp )) ”
  &&  “ ((j + mp ) <= haystack_len) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= (needle_len - mp )) ”
  &&  “ ((needle_len - mp ) < needle_len) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (0 <= (i + 1 ))) (PreH24 : ((i + 1 ) <= suffix)),
  TT && emp 
|--
  “ (periodic_memory_match hay0 needle0 (j + mp ) mp (needle_len - mp ) ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + mp )) ((needle_len - mp ))) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_17_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (0 <= (i + 1 ))) (PreH24 : ((i + 1 ) <= suffix)),
  (periodic_memory_match hay0 needle0 (j + mp ) mp (needle_len - mp ) )
.

Definition two_way_long_needle_entail_wit_17_1_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((i + 1 ) >= (memory + 1 ))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (memory < (i + 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH9 : (shift_table_sound hay0 needle0 table )) (PreH10 : (haystack > 0)) (PreH11 : (needle > 0)) (PreH12 : (32 < needle_len)) (PreH13 : (needle_len <= haystack_len)) (PreH14 : (haystack_len <= INT_MAX)) (PreH15 : (0 <= j)) (PreH16 : (j <= (haystack_len - needle_len ))) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)) (PreH23 : (0 <= (i + 1 ))) (PreH24 : ((i + 1 ) <= suffix)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + mp )) ((needle_len - mp ))) X )
.

Definition two_way_long_needle_entail_wit_17_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j suffix i )) (PreH9 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH10 : (shift_table_sound hay0 needle0 table )) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= haystack_len)) (PreH15 : (haystack_len <= INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : (suffix <= i)) (PreH25 : (memory <= i)) (PreH26 : (i <= (needle_len - 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix ) + 1 ) )) (0)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 (j + ((i - suffix ) + 1 ) ) mp 0 ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= (j + ((i - suffix ) + 1 ) )) ”
  &&  “ ((j + ((i - suffix ) + 1 ) ) <= haystack_len) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < needle_len) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j suffix i )) (PreH9 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH10 : (shift_table_sound hay0 needle0 table )) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= haystack_len)) (PreH15 : (haystack_len <= INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : (suffix <= i)) (PreH25 : (memory <= i)) (PreH26 : (i <= (needle_len - 1 ))),
  TT && emp 
|--
  “ (periodic_memory_match hay0 needle0 (j + ((i - suffix ) + 1 ) ) mp 0 ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix ) + 1 ) )) (0)) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_17_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j suffix i )) (PreH9 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH10 : (shift_table_sound hay0 needle0 table )) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= haystack_len)) (PreH15 : (haystack_len <= INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : (suffix <= i)) (PreH25 : (memory <= i)) (PreH26 : (i <= (needle_len - 1 ))),
  (periodic_memory_match hay0 needle0 (j + ((i - suffix ) + 1 ) ) mp 0 )
.

Definition two_way_long_needle_entail_wit_17_2_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH5 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH6 : (repetitive_split needle0 suffix mp )) (PreH7 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH8 : (matched_range hay0 needle0 j suffix i )) (PreH9 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH10 : (shift_table_sound hay0 needle0 table )) (PreH11 : (haystack > 0)) (PreH12 : (needle > 0)) (PreH13 : (32 < needle_len)) (PreH14 : (needle_len <= haystack_len)) (PreH15 : (haystack_len <= INT_MAX)) (PreH16 : (0 <= j)) (PreH17 : (j <= (haystack_len - needle_len ))) (PreH18 : (0 < mp)) (PreH19 : (mp <= needle_len)) (PreH20 : (0 <= suffix)) (PreH21 : (suffix < needle_len)) (PreH22 : (0 <= memory)) (PreH23 : (memory < needle_len)) (PreH24 : (suffix <= i)) (PreH25 : (memory <= i)) (PreH26 : (i <= (needle_len - 1 ))),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + ((i - suffix ) + 1 ) )) (0)) X )
.

Definition two_way_long_needle_entail_wit_17_3 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (valid_skip hay0 needle0 j shift )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < shift)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)),
  ((( &( "shift" ) )) # Int  |-> shift)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + shift )) (0)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 (j + shift ) mp 0 ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= (j + shift )) ”
  &&  “ ((j + shift ) <= haystack_len) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < needle_len) ”
  &&  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (valid_skip hay0 needle0 j shift )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < shift)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)),
  TT && emp 
|--
  “ ((j + shift ) <= haystack_len) ”
  &&  “ (periodic_memory_match hay0 needle0 (j + shift ) mp 0 ) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + shift )) (0)) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_17_3_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (valid_skip hay0 needle0 j shift )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < shift)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)),
  ((j + shift ) <= haystack_len)
.

Definition two_way_long_needle_entail_wit_17_3_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (valid_skip hay0 needle0 j shift )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < shift)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)),
  (periodic_memory_match hay0 needle0 (j + shift ) mp 0 )
.

Definition two_way_long_needle_entail_wit_17_3_split_goal_3 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (valid_skip hay0 needle0 j shift )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < shift)) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) ((j + shift )) (0)) X )
.

Definition two_way_long_needle_entail_wit_18_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix > (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) ((suffix + 1 )) (0)) X ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= haystack_len) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 < (suffix + 1 )) ”
  &&  “ ((suffix + 1 ) <= needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix > (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) ((suffix + 1 )) (0)) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_18_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix > (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) ((suffix + 1 )) (0)) X )
.

Definition two_way_long_needle_entail_wit_18_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (((needle_len - suffix ) + 1 )) (0)) X ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= haystack_len) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 < ((needle_len - suffix ) + 1 )) ”
  &&  “ (((needle_len - suffix ) + 1 ) <= needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  TT && emp 
|--
  “ (((needle_len - suffix ) + 1 ) <= needle_len) ”
  &&  “ (0 < suffix) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (((needle_len - suffix ) + 1 )) (0)) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_18_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  (((needle_len - suffix ) + 1 ) <= needle_len)
.

Definition two_way_long_needle_entail_wit_18_2_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  (0 < suffix)
.

Definition two_way_long_needle_entail_wit_18_2_split_goal_3 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (retval: Z)  (PreH1 : (suffix <= (needle_len - suffix ))) (PreH2 : (retval <> 0)) (PreH3 : (memcmp_result needle0 0 mp suffix retval )) (PreH4 : (INT_MIN <= retval)) (PreH5 : (retval <= INT_MAX)) (PreH6 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH7 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (haystack > 0)) (PreH13 : (needle > 0)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : ((mp + suffix ) <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (((needle_len - suffix ) + 1 )) (0)) X )
.

Definition two_way_long_needle_entail_wit_19 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 < period)) (PreH15 : (period <= needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= ((j + needle_len ) - 1 )) ”
  &&  “ (((j + needle_len ) - 1 ) < haystack_len) ”
  &&  “ (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0))) ”
  &&  “ (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 < period)) (PreH15 : (period <= needle_len)),
  TT && emp 
|--
  “ (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256) ”
  &&  “ (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0))) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_19_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 < period)) (PreH15 : (period <= needle_len)),
  (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)
.

Definition two_way_long_needle_entail_wit_19_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (j <= (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 < period)) (PreH15 : (period <= needle_len)),
  (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
.

Definition two_way_long_needle_entail_wit_20 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 <= ((j + needle_len ) - 1 ))) (PreH12 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH13 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH14 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH15 : (0 < suffix)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X ) ”
  &&  “ (valid_skip hay0 needle0 j (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0)) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 <= ((j + needle_len ) - 1 ))) (PreH12 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH13 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH14 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH15 : (0 < suffix)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  TT && emp 
|--
  “ (valid_skip hay0 needle0 j (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_20_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (0 < (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 <= ((j + needle_len ) - 1 ))) (PreH12 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH13 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH14 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH15 : (0 < suffix)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  (valid_skip hay0 needle0 j (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) )
.

Definition two_way_long_needle_entail_wit_21 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (0 >= (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 <= ((j + needle_len ) - 1 ))) (PreH12 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH13 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH14 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH15 : (0 < suffix)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X ) ”
  &&  “ ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) = 0) ”
  &&  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (0 >= (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 <= ((j + needle_len ) - 1 ))) (PreH12 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH13 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH14 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH15 : (0 < suffix)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  TT && emp 
|--
  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) = 0) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_21_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (0 >= (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 <= ((j + needle_len ) - 1 ))) (PreH12 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH13 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH14 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH15 : (0 < suffix)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  (match_cond hay0 needle0 j (needle_len - 1 ) )
.

Definition two_way_long_needle_entail_wit_21_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (0 >= (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 <= ((j + needle_len ) - 1 ))) (PreH12 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH13 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH14 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH15 : (0 < suffix)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  ((Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0) = 0)
.

Definition two_way_long_needle_entail_wit_22 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (shift = 0)) (PreH3 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((suffix + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (suffix)) X ) ”
  &&  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (suffix <= suffix) ”
  &&  “ (suffix <= (needle_len - 1 )) ”
  &&  “ (0 <= (suffix + j )) ”
  &&  “ ((suffix + j ) < haystack_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + ((suffix + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (shift = 0)) (PreH3 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (suffix)) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_22_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (shift = 0)) (PreH3 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (suffix)) X )
.

Definition two_way_long_needle_entail_wit_23 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + 1 ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) ((i + 1 ))) X ) ”
  &&  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (suffix <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (needle_len - 1 )) ”
  &&  “ (0 <= ((i + 1 ) + j )) ”
  &&  “ (((i + 1 ) + j ) < haystack_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + 1 ) + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) ((i + 1 ))) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_23_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i < (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) ((i + 1 ))) X )
.

Definition two_way_long_needle_entail_wit_24 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix - 1 ) + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) ((suffix - 1 ))) X ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= ((suffix - 1 ) + 1 )) ”
  &&  “ (((suffix - 1 ) + 1 ) <= suffix) ”
  &&  “ (0 <= (((suffix - 1 ) + 1 ) + j )) ”
  &&  “ ((((suffix - 1 ) + 1 ) + j ) <= haystack_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((suffix - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((suffix - 1 ) + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) ((suffix - 1 ))) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_24_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) <= i)) (PreH2 : (i >= (needle_len - 1 ))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH4 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (suffix <= i)) (PreH17 : (i <= (needle_len - 1 ))) (PreH18 : (0 <= (i + j ))) (PreH19 : ((i + j ) < haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) ((suffix - 1 ))) X )
.

Definition two_way_long_needle_entail_wit_25 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i + (-1) ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i + j ) + (-1) ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) ((i - 1 ))) X ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) <= suffix) ”
  &&  “ (0 <= (((i - 1 ) + 1 ) + j )) ”
  &&  “ ((((i - 1 ) + 1 ) + j ) <= haystack_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  ((( &( "pneedle" ) )) # Ptr  |-> (needle + ((i - 1 ) * sizeof(UCHAR))))
  **  ((( &( "phaystack" ) )) # Ptr  |-> (haystack + (((i - 1 ) + j ) * sizeof(UCHAR))))
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) ((i - 1 ))) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_25_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((Znth i needle0 0) = (Znth (i + j ) hay0 0))) (PreH2 : (i <> (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) ((i - 1 ))) X )
.

Definition two_way_long_needle_entail_wit_26_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i <> (-1))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= suffix)) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) ((j + period ))) X ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= (j + period )) ”
  &&  “ ((j + period ) <= haystack_len) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i <> (-1))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= suffix)) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) ((j + period ))) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_26_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i <> (-1))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 < suffix)) (PreH14 : (0 <= suffix)) (PreH15 : (suffix < needle_len)) (PreH16 : (0 <= (i + 1 ))) (PreH17 : ((i + 1 ) <= suffix)) (PreH18 : (0 <= ((i + 1 ) + j ))) (PreH19 : (((i + 1 ) + j ) <= haystack_len)) (PreH20 : (0 < period)) (PreH21 : (period <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) ((j + period ))) X )
.

Definition two_way_long_needle_entail_wit_26_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH5 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (suffix <= i)) (PreH18 : (i <= (needle_len - 1 ))) (PreH19 : (0 <= (i + j ))) (PreH20 : ((i + j ) < haystack_len)) (PreH21 : (0 < period)) (PreH22 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) ((j + ((i - suffix ) + 1 ) ))) X ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= (j + ((i - suffix ) + 1 ) )) ”
  &&  “ ((j + ((i - suffix ) + 1 ) ) <= haystack_len) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH5 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (suffix <= i)) (PreH18 : (i <= (needle_len - 1 ))) (PreH19 : (0 <= (i + j ))) (PreH20 : ((i + j ) < haystack_len)) (PreH21 : (0 < period)) (PreH22 : (period <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) ((j + ((i - suffix ) + 1 ) ))) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_26_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((needle_len - 1 ) > i)) (PreH2 : ((Znth i needle0 0) <> (Znth (i + j ) hay0 0))) (PreH3 : (i < (needle_len - 1 ))) (PreH4 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH5 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (suffix <= i)) (PreH18 : (i <= (needle_len - 1 ))) (PreH19 : (0 <= (i + j ))) (PreH20 : ((i + j ) < haystack_len)) (PreH21 : (0 < period)) (PreH22 : (period <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) ((j + ((i - suffix ) + 1 ) ))) X )
.

Definition two_way_long_needle_entail_wit_26_3 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (valid_skip hay0 needle0 j shift )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < shift)) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  ((( &( "shift" ) )) # Int  |-> shift)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  EX (table_2: (@list Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) ((j + shift ))) X ) ”
  &&  “ (shift_table_sound hay0 needle0 table_2 ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= (j + shift )) ”
  &&  “ ((j + shift ) <= haystack_len) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  ((( &( "shift" ) )) # Int  |->_)
  **  (IntArray.full ( &( "shift_table" ) ) 256 table_2 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (valid_skip hay0 needle0 j shift )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < shift)) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  TT && emp 
|--
  “ ((j + shift ) <= haystack_len) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) ((j + shift ))) X ) ”
  &&  emp
).

Definition two_way_long_needle_entail_wit_26_3_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (valid_skip hay0 needle0 j shift )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < shift)) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  ((j + shift ) <= haystack_len)
.

Definition two_way_long_needle_entail_wit_26_3_split_goal_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z) (shift: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (valid_skip hay0 needle0 j shift )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < shift)) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 < period)) (PreH16 : (period <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) ((j + shift ))) X )
.

Definition two_way_long_needle_return_wit_1 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= haystack_len)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= haystack_len)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X ) ”
  &&  emp
).

Definition two_way_long_needle_return_wit_1_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= haystack_len)) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X )
.

Definition two_way_long_needle_return_wit_2 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 < period)) (PreH15 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 < period)) (PreH15 : (period <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X ) ”
  &&  emp
).

Definition two_way_long_needle_return_wit_2_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (j > (haystack_len - needle_len ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= haystack_len)) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 < period)) (PreH15 : (period <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (0) (sizeof(UCHAR))))) X )
.

Definition two_way_long_needle_return_wit_3 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : (i = (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : (i = (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X ) ”
  &&  emp
).

Definition two_way_long_needle_return_wit_3_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i = (-1))) (PreH2 : (i = (-1))) (PreH3 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (0 <= (i + 1 ))) (PreH16 : ((i + 1 ) <= suffix)) (PreH17 : (0 <= ((i + 1 ) + j ))) (PreH18 : (((i + 1 ) + j ) <= haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X )
.

Definition two_way_long_needle_return_wit_4 :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)) (PreH20 : (0 <= (i + 1 ))) (PreH21 : ((i + 1 ) <= suffix)) (PreH22 : ((i + 1 ) < (memory + 1 ))),
  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)) (PreH20 : (0 <= (i + 1 ))) (PreH21 : ((i + 1 ) <= suffix)) (PreH22 : ((i + 1 ) < (memory + 1 ))),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X ) ”
  &&  emp
).

Definition two_way_long_needle_return_wit_4_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH6 : (shift_table_sound hay0 needle0 table )) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (32 < needle_len)) (PreH10 : (needle_len <= haystack_len)) (PreH11 : (haystack_len <= INT_MAX)) (PreH12 : (0 <= j)) (PreH13 : (j <= (haystack_len - needle_len ))) (PreH14 : (0 < mp)) (PreH15 : (mp <= needle_len)) (PreH16 : (0 <= suffix)) (PreH17 : (suffix < needle_len)) (PreH18 : (0 <= memory)) (PreH19 : (memory < needle_len)) (PreH20 : (0 <= (i + 1 ))) (PreH21 : ((i + 1 ) <= suffix)) (PreH22 : ((i + 1 ) < (memory + 1 ))),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) ((haystack + (j * sizeof(UCHAR)))) (sizeof(UCHAR))))) X )
.

Definition two_way_long_needle_partial_solve_wit_1_pure :=
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z)  (PreH1 : (haystack_len = hn)) (PreH2 : (needle_len = nn)) (PreH3 : (32 < needle_len)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= INT_MAX)) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (IntArray.undef_full ( &( "shift_table" ) ) 256 )
  **  ((( &( "suffix" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) (@option Z)) ((critical_factorization_prog (needle0))) ((two_way_generic_after_factorization (hay0) (needle0)))) X ) ”
) \/
(
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z)  (PreH1 : (needle_len <= INT_MAX)) (PreH2 : (needle_len >= INT_MIN)) (PreH3 : (haystack_len >= INT_MIN)) (PreH4 : (haystack_len = hn)) (PreH5 : (needle_len = nn)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (IntArray.undef_full ( &( "shift_table" ) ) 256 )
  **  ((( &( "suffix" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) (@option Z)) ((critical_factorization_prog (needle0))) ((two_way_generic_after_factorization (hay0) (needle0)))) X ) ”
).

Definition two_way_long_needle_partial_solve_wit_1_pure_split_goal_1 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z)  (PreH1 : (needle_len <= INT_MAX)) (PreH2 : (needle_len >= INT_MIN)) (PreH3 : (haystack_len >= INT_MIN)) (PreH4 : (haystack_len = hn)) (PreH5 : (needle_len = nn)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (IntArray.undef_full ( &( "shift_table" ) ) 256 )
  **  ((( &( "suffix" ) )) # Int  |->_)
  **  ((( &( "period" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "haystack" ) )) # Ptr  |-> haystack)
  **  ((( &( "haystack_len" ) )) # Int  |-> haystack_len)
  **  ((( &( "needle" ) )) # Ptr  |-> needle)
  **  ((( &( "needle_len" ) )) # Int  |-> needle_len)
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) (@option Z)) ((critical_factorization_prog (needle0))) ((two_way_generic_after_factorization (hay0) (needle0)))) X ) ”
.

Definition two_way_long_needle_partial_solve_wit_1_aux :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z)  (PreH1 : (haystack_len = hn)) (PreH2 : (needle_len = nn)) (PreH3 : (32 < needle_len)) (PreH4 : (needle_len <= haystack_len)) (PreH5 : (haystack_len <= INT_MAX)) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X )),
  (IntArray.undef_full ( &( "shift_table" ) ) 256 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) (@option Z)) ((critical_factorization_prog (needle0))) ((two_way_generic_after_factorization (hay0) (needle0)))) X ) ”
  &&  “ (needle_len = needle_len) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  “ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X ) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.undef_full ( &( "shift_table" ) ) 256 )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_long_needle_partial_solve_wit_1 := two_way_long_needle_partial_solve_wit_1_pure -> two_way_long_needle_partial_solve_wit_1_aux.

Definition two_way_long_needle_partial_solve_wit_2 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (suffix: Z) (i: Z)  (PreH1 : (i < (Z.shiftl 1 8))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= 256)) (PreH11 : (0 < mp)) (PreH12 : (mp <= needle_len)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : ((mp + suffix ) <= needle_len)),
  (IntArray.seg ( &( "shift_table" ) ) 0 i ((@repeat_Z Z) (needle_len) (i)) )
  **  (IntArray.undef_seg ( &( "shift_table" ) ) i 256 )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (i < (Z.shiftl 1 8)) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 256) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ ((mp + suffix ) <= needle_len) ”
  &&  (((( &( "shift_table" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "shift_table" ) ) (i + 1 ) 256 )
  **  (IntArray.seg ( &( "shift_table" ) ) 0 i ((@repeat_Z Z) (needle_len) (i)) )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
.

Definition two_way_long_needle_partial_solve_wit_3 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z) (i: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_build_prefix needle0 i table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 <= i)) (PreH10 : (i < needle_len)) (PreH11 : (0 <= ((@Znth Z) (i) (needle0) (0)))) (PreH12 : (((@Znth Z) (i) (needle0) (0)) < 256)) (PreH13 : (0 < mp)) (PreH14 : (mp <= needle_len)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : ((mp + suffix ) <= needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (i) (needle0) (0)))
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (shift_table_build_prefix needle0 i table ) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < needle_len) ”
  &&  “ (0 <= ((@Znth Z) (i) (needle0) (0))) ”
  &&  “ (((@Znth Z) (i) (needle0) (0)) < 256) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ ((mp + suffix ) <= needle_len) ”
  &&  (((( &( "shift_table" ) ) + (((@Znth Z) (i) (needle0) (0)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "shift_table" ) ) ((@Znth Z) (i) (needle0) (0)) 0 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (i) (needle0) (0)))
.

Definition two_way_long_needle_partial_solve_wit_4 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (32 < needle_len)) (PreH5 : (needle_len <= haystack_len)) (PreH6 : (haystack_len <= INT_MAX)) (PreH7 : (haystack > 0)) (PreH8 : (needle > 0)) (PreH9 : (0 < mp)) (PreH10 : (mp <= needle_len)) (PreH11 : (0 <= suffix)) (PreH12 : (suffix < needle_len)) (PreH13 : ((mp + suffix ) <= needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (needle = (needle + (0 * sizeof(UCHAR) ) )) ”
  &&  “ ((needle + (mp * sizeof(UCHAR))) = (needle + (mp * sizeof(UCHAR) ) )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= mp) ”
  &&  “ (0 <= suffix) ”
  &&  “ ((0 + suffix ) <= needle_len) ”
  &&  “ ((mp + suffix ) <= needle_len) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit (@option Z))) ((two_way_generic_after_factorization (hay0) (needle0))) (((@maketuple Z Z) (suffix) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (shift_table_sound hay0 needle0 table ) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ ((mp + suffix ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_long_needle_partial_solve_wit_5 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X )) (PreH2 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH3 : (repetitive_split needle0 suffix mp )) (PreH4 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH5 : (shift_table_sound hay0 needle0 table )) (PreH6 : (haystack > 0)) (PreH7 : (needle > 0)) (PreH8 : (32 < needle_len)) (PreH9 : (needle_len <= haystack_len)) (PreH10 : (haystack_len <= INT_MAX)) (PreH11 : (0 <= j)) (PreH12 : (j <= (haystack_len - needle_len ))) (PreH13 : (0 <= ((j + needle_len ) - 1 ))) (PreH14 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH15 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH16 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH17 : (0 < mp)) (PreH18 : (mp <= needle_len)) (PreH19 : (0 <= suffix)) (PreH20 : (suffix < needle_len)) (PreH21 : (0 <= memory)) (PreH22 : (memory < needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from (hay0) (needle0) (suffix) (mp) (j) (memory)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (shift_table_sound hay0 needle0 table ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= ((j + needle_len ) - 1 )) ”
  &&  “ (((j + needle_len ) - 1 ) < haystack_len) ”
  &&  “ (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0))) ”
  &&  “ (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  (((( &( "shift_table" ) ) + (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) * sizeof(INT)))) # Int  |-> (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))
  **  (IntArray.missing_i ( &( "shift_table" ) ) ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) 0 256 table )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
.

Definition two_way_long_needle_partial_solve_wit_6 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (i < (needle_len - 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (matched_range hay0 needle0 j suffix i )) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (suffix <= i)) (PreH23 : (memory <= i)) (PreH24 : (i <= (needle_len - 1 ))),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (i < (needle_len - 1 )) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (matched_range hay0 needle0 j suffix i ) ”
  &&  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (suffix <= i) ”
  &&  “ (memory <= i) ”
  &&  “ (i <= (needle_len - 1 )) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i needle0 0))
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_long_needle_partial_solve_wit_7 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (i < (needle_len - 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (matched_range hay0 needle0 j suffix i )) (PreH7 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH8 : (shift_table_sound hay0 needle0 table )) (PreH9 : (haystack > 0)) (PreH10 : (needle > 0)) (PreH11 : (32 < needle_len)) (PreH12 : (needle_len <= haystack_len)) (PreH13 : (haystack_len <= INT_MAX)) (PreH14 : (0 <= j)) (PreH15 : (j <= (haystack_len - needle_len ))) (PreH16 : (0 < mp)) (PreH17 : (mp <= needle_len)) (PreH18 : (0 <= suffix)) (PreH19 : (suffix < needle_len)) (PreH20 : (0 <= memory)) (PreH21 : (memory < needle_len)) (PreH22 : (suffix <= i)) (PreH23 : (memory <= i)) (PreH24 : (i <= (needle_len - 1 ))),
  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (i < (needle_len - 1 )) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_right (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (matched_range hay0 needle0 j suffix i ) ”
  &&  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (suffix <= i) ”
  &&  “ (memory <= i) ”
  &&  “ (i <= (needle_len - 1 )) ”
  &&  (((haystack + ((i + j ) * sizeof(UCHAR)))) # UChar  |-> (Znth (i + j ) hay0 0))
  **  (UCharArray.missing_i haystack (i + j ) 0 haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
.

Definition two_way_long_needle_partial_solve_wit_8 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory < (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (0 <= memory)) (PreH20 : (memory < needle_len)) (PreH21 : (0 <= (i + 1 ))) (PreH22 : ((i + 1 ) <= suffix)),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (memory < (i + 1 )) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (matched_range hay0 needle0 j (i + 1 ) needle_len ) ”
  &&  “ (shift_table_sound hay0 needle0 table ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= suffix) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i needle0 0))
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_long_needle_partial_solve_wit_9 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (mp: Z) (table: (@list Z)) (i: Z) (memory: Z) (j: Z) (suffix: Z)  (PreH1 : (memory < (i + 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X )) (PreH3 : (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) )) (PreH4 : (repetitive_split needle0 suffix mp )) (PreH5 : (periodic_memory_match hay0 needle0 j mp memory )) (PreH6 : (matched_range hay0 needle0 j (i + 1 ) needle_len )) (PreH7 : (shift_table_sound hay0 needle0 table )) (PreH8 : (haystack > 0)) (PreH9 : (needle > 0)) (PreH10 : (32 < needle_len)) (PreH11 : (needle_len <= haystack_len)) (PreH12 : (haystack_len <= INT_MAX)) (PreH13 : (0 <= j)) (PreH14 : (j <= (haystack_len - needle_len ))) (PreH15 : (0 < mp)) (PreH16 : (mp <= needle_len)) (PreH17 : (0 <= suffix)) (PreH18 : (suffix < needle_len)) (PreH19 : (0 <= memory)) (PreH20 : (memory < needle_len)) (PreH21 : (0 <= (i + 1 ))) (PreH22 : ((i + 1 ) <= suffix)),
  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (memory < (i + 1 )) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_periodic_from_left (hay0) (needle0) (suffix) (mp) (j) (memory) (i)) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (suffix) (mp)) ) ”
  &&  “ (repetitive_split needle0 suffix mp ) ”
  &&  “ (periodic_memory_match hay0 needle0 j mp memory ) ”
  &&  “ (matched_range hay0 needle0 j (i + 1 ) needle_len ) ”
  &&  “ (shift_table_sound hay0 needle0 table ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= memory) ”
  &&  “ (memory < needle_len) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= suffix) ”
  &&  (((haystack + ((i + j ) * sizeof(UCHAR)))) # UChar  |-> (Znth (i + j ) hay0 0))
  **  (UCharArray.missing_i haystack (i + j ) 0 haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
.

Definition two_way_long_needle_partial_solve_wit_10 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (j: Z) (period: Z) (suffix: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X )) (PreH2 : (shift_table_sound hay0 needle0 table )) (PreH3 : (haystack > 0)) (PreH4 : (needle > 0)) (PreH5 : (32 < needle_len)) (PreH6 : (needle_len <= haystack_len)) (PreH7 : (haystack_len <= INT_MAX)) (PreH8 : (0 <= j)) (PreH9 : (j <= (haystack_len - needle_len ))) (PreH10 : (0 <= ((j + needle_len ) - 1 ))) (PreH11 : (((j + needle_len ) - 1 ) < haystack_len)) (PreH12 : (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))) (PreH13 : (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256)) (PreH14 : (0 < suffix)) (PreH15 : (0 <= suffix)) (PreH16 : (suffix < needle_len)) (PreH17 : (0 < period)) (PreH18 : (period <= needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from (hay0) (needle0) (suffix) (period) (j)) X ) ”
  &&  “ (shift_table_sound hay0 needle0 table ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 <= ((j + needle_len ) - 1 )) ”
  &&  “ (((j + needle_len ) - 1 ) < haystack_len) ”
  &&  “ (0 <= ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0))) ”
  &&  “ (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) < 256) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  (((( &( "shift_table" ) ) + (((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) * sizeof(INT)))) # Int  |-> (Znth ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) table 0))
  **  (IntArray.missing_i ( &( "shift_table" ) ) ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)) 0 256 table )
  **  (UCharArray.missing_i haystack ((j + needle_len ) - 1 ) 0 haystack_len hay0 )
  **  (((haystack + (((j + needle_len ) - 1 ) * sizeof(UCHAR)))) # UChar  |-> ((@Znth Z) (((j + needle_len ) - 1 )) (hay0) (0)))
  **  (UCharArray.full needle needle_len needle0 )
.

Definition two_way_long_needle_partial_solve_wit_11 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i < (needle_len - 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH3 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (suffix <= i)) (PreH16 : (i <= (needle_len - 1 ))) (PreH17 : (0 <= (i + j ))) (PreH18 : ((i + j ) < haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (i < (needle_len - 1 )) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X ) ”
  &&  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (suffix <= i) ”
  &&  “ (i <= (needle_len - 1 )) ”
  &&  “ (0 <= (i + j )) ”
  &&  “ ((i + j ) < haystack_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i needle0 0))
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_long_needle_partial_solve_wit_12 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i < (needle_len - 1 ))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X )) (PreH3 : (match_cond hay0 needle0 j (needle_len - 1 ) )) (PreH4 : (shift_table_sound hay0 needle0 table )) (PreH5 : (haystack > 0)) (PreH6 : (needle > 0)) (PreH7 : (32 < needle_len)) (PreH8 : (needle_len <= haystack_len)) (PreH9 : (haystack_len <= INT_MAX)) (PreH10 : (0 <= j)) (PreH11 : (j <= (haystack_len - needle_len ))) (PreH12 : (0 < suffix)) (PreH13 : (0 <= suffix)) (PreH14 : (suffix < needle_len)) (PreH15 : (suffix <= i)) (PreH16 : (i <= (needle_len - 1 ))) (PreH17 : (0 <= (i + j ))) (PreH18 : ((i + j ) < haystack_len)) (PreH19 : (0 < period)) (PreH20 : (period <= needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (i < (needle_len - 1 )) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_right (hay0) (needle0) (suffix) (period) (j) (i)) X ) ”
  &&  “ (match_cond hay0 needle0 j (needle_len - 1 ) ) ”
  &&  “ (shift_table_sound hay0 needle0 table ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (suffix <= i) ”
  &&  “ (i <= (needle_len - 1 )) ”
  &&  “ (0 <= (i + j )) ”
  &&  “ ((i + j ) < haystack_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  (((haystack + ((i + j ) * sizeof(UCHAR)))) # UChar  |-> (Znth (i + j ) hay0 0))
  **  (UCharArray.missing_i haystack (i + j ) 0 haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
.

Definition two_way_long_needle_partial_solve_wit_13 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (i + 1 ))) (PreH15 : ((i + 1 ) <= suffix)) (PreH16 : (0 <= ((i + 1 ) + j ))) (PreH17 : (((i + 1 ) + j ) <= haystack_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
|--
  “ (i <> (-1)) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X ) ”
  &&  “ (shift_table_sound hay0 needle0 table ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= suffix) ”
  &&  “ (0 <= ((i + 1 ) + j )) ”
  &&  “ (((i + 1 ) + j ) <= haystack_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  (((needle + (i * sizeof(UCHAR)))) # UChar  |-> (Znth i needle0 0))
  **  (UCharArray.missing_i needle i 0 needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
.

Definition two_way_long_needle_partial_solve_wit_14 :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (X: ((@option Z) -> (unit -> Prop))) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) (table: (@list Z)) (i: Z) (j: Z) (period: Z) (suffix: Z)  (PreH1 : (i <> (-1))) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X )) (PreH3 : (shift_table_sound hay0 needle0 table )) (PreH4 : (haystack > 0)) (PreH5 : (needle > 0)) (PreH6 : (32 < needle_len)) (PreH7 : (needle_len <= haystack_len)) (PreH8 : (haystack_len <= INT_MAX)) (PreH9 : (0 <= j)) (PreH10 : (j <= (haystack_len - needle_len ))) (PreH11 : (0 < suffix)) (PreH12 : (0 <= suffix)) (PreH13 : (suffix < needle_len)) (PreH14 : (0 <= (i + 1 ))) (PreH15 : ((i + 1 ) <= suffix)) (PreH16 : (0 <= ((i + 1 ) + j ))) (PreH17 : (((i + 1 ) + j ) <= haystack_len)) (PreH18 : (0 < period)) (PreH19 : (period <= needle_len)),
  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
  **  (UCharArray.full haystack haystack_len hay0 )
|--
  “ (i <> (-1)) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (generic_match_from_left (hay0) (needle0) (suffix) (period) (j) (0) (i)) X ) ”
  &&  “ (shift_table_sound hay0 needle0 table ) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (haystack_len - needle_len )) ”
  &&  “ (0 < suffix) ”
  &&  “ (0 <= suffix) ”
  &&  “ (suffix < needle_len) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= suffix) ”
  &&  “ (0 <= ((i + 1 ) + j )) ”
  &&  “ (((i + 1 ) + j ) <= haystack_len) ”
  &&  “ (0 < period) ”
  &&  “ (period <= needle_len) ”
  &&  (((haystack + ((i + j ) * sizeof(UCHAR)))) # UChar  |-> (Znth (i + j ) hay0 0))
  **  (UCharArray.missing_i haystack (i + j ) 0 haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  (IntArray.full ( &( "shift_table" ) ) 256 table )
.

(* Shallow FunAssertion specs for two_way_long_needle. *)
Definition two_way_long_needle_sig : FuncSig := ([ * u8; i32;  * u8; i32],  * void)%ctype.

Definition two_way_long_needle_low_level_spec : Spec two_way_long_needle_sig :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
ALL (X: ((@option Z) -> (unit -> Prop))),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '(haystack, (haystack_len, (needle, needle_len))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '(haystack, (haystack_len, (needle, needle_len))) retval =>
  (“ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.

Definition two_way_long_needle_high_level_spec : Spec two_way_long_needle_sig :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '(haystack, (haystack_len, (needle, needle_len))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '(haystack, (haystack_len, (needle, needle_len))) retval =>
  (EX (ret: (@option Z)) ,
  “ (match_post hay0 needle0 ret ) ”
  &&  “ ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))) = ret) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.

Definition two_way_long_needle_low_level_spec_entail_high_level_spec :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) ,
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 ))
|--
EX (hay0_2: (@list Z)) (needle0_2: (@list Z)) (hn_2: Z) (nn_2: Z) (X: ((@option Z) -> (unit -> Prop))) ,
  (“ (haystack_len = hn_2) ”
  &&  “ (needle_len = nn_2) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0_2) (needle0_2)) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0_2 )
  **  (UCharArray.full needle needle_len needle0_2 ))
  **
  (ALL (retval: Z),
  (“ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0_2 )
  **  (UCharArray.full needle needle_len needle0_2 ))
  -*
  (EX (ret: (@option Z)) ,
  “ (match_post hay0 needle0 ret ) ”
  &&  “ ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))) = ret) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
.

(* Shallow FunAssertion specs for two_way_short_needle. *)
Definition two_way_short_needle_sig : FuncSig := ([ * u8; i32;  * u8; i32],  * void)%ctype.

Definition two_way_short_needle_low_level_spec : Spec two_way_short_needle_sig :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
ALL (X: ((@option Z) -> (unit -> Prop))),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '(haystack, (haystack_len, (needle, needle_len))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '(haystack, (haystack_len, (needle, needle_len))) retval =>
  (“ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.

Definition two_way_short_needle_high_level_spec : Spec two_way_short_needle_sig :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '(haystack, (haystack_len, (needle, needle_len))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '(haystack, (haystack_len, (needle, needle_len))) retval =>
  (EX (ret: (@option Z)) ,
  “ (match_post hay0 needle0 ret ) ”
  &&  “ ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))) = ret) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.

Definition two_way_short_needle_low_level_spec_entail_high_level_spec :=
forall (hay0: (@list Z)) (needle0: (@list Z)) (hn: Z) (nn: Z) (haystack: Z) (haystack_len: Z) (needle: Z) (needle_len: Z) ,
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 ))
|--
EX (hay0_2: (@list Z)) (needle0_2: (@list Z)) (hn_2: Z) (nn_2: Z) (X: ((@option Z) -> (unit -> Prop))) ,
  (“ (haystack_len = hn_2) ”
  &&  “ (needle_len = nn_2) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0_2) (needle0_2)) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0_2 )
  **  (UCharArray.full needle needle_len needle0_2 ))
  **
  (ALL (retval: Z),
  (“ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0_2 )
  **  (UCharArray.full needle needle_len needle0_2 ))
  -*
  (EX (ret: (@option Z)) ,
  “ (match_post hay0 needle0 ret ) ”
  &&  “ ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))) = ret) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
.

(* Shallow FunAssertion specs for critical_factorization. *)
Definition critical_factorization_sig : FuncSig := ([ * u8; i32;  * i32], i32)%ctype.

Definition critical_factorization_low_level_spec : Spec critical_factorization_sig :=
  fun F =>
ALL (needle0: (@list Z)),
ALL (n0: Z),
ALL (X: ((Z * Z) -> (unit -> Prop))),
HoareFun ([ * u8; i32;  * i32], i32)%ctype
  (fun '(needle, (needle_len, period)) =>
  (“ ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)))
  (fun '(needle, (needle_len, period)) retval =>
  (EX (mp: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * Z)) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)))
  F.

Definition critical_factorization_bind_spec : Spec critical_factorization_sig :=
  fun F =>
ALL B : Type,
ALL (needle0: (@list Z)),
ALL (n0: Z),
ALL (X: (B -> (unit -> Prop))),
ALL (f: ((Z * Z) -> (@ MonadErr.M  unit B))),
HoareFun ([ * u8; i32;  * i32], i32)%ctype
  (fun '(needle, (needle_len, period)) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) B) ((critical_factorization_prog (needle0))) (f)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)))
  (fun '(needle, (needle_len, period)) retval =>
  (EX (mp: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit B)) (f) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)))
  F.

Definition critical_factorization_long_needle_bind_spec : Spec critical_factorization_sig :=
  fun F =>
ALL C : Type,
ALL (needle0: (@list Z)),
ALL (n0: Z),
ALL (X: (C -> (unit -> Prop))),
ALL (f: ((Z * Z) -> (@ MonadErr.M  unit C))),
HoareFun ([ * u8; i32;  * i32], i32)%ctype
  (fun '(needle, (needle_len, period)) =>
  (“ ((@safeExec unit C) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) C) ((critical_factorization_prog (needle0))) (f)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)))
  (fun '(needle, (needle_len, period)) retval =>
  (EX (mp: Z) ,
  “ ((@safeExec unit C) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit C)) (f) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (retval) (mp)) ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)))
  F.

Definition critical_factorization_low_level_spec_entail_bind_spec :=
forall (B: Type) (needle0: (@list Z)) (n0: Z) (X: (B -> (unit -> Prop))) (f: ((Z * Z) -> (@ MonadErr.M  unit B))) (needle: Z) (needle_len: Z) (period: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) B) ((critical_factorization_prog (needle0))) (f)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_))
|--
EX (needle0_2: (@list Z)) (n0_2: Z) (X_2: ((Z * Z) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0_2)) X_2 ) ”
  &&  “ (needle_len = n0_2) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0_2 )
  **  ((period) # Int  |->_))
  **
  (ALL (retval: Z),
  (EX (mp_2: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * Z)) (((@maketuple Z Z) (retval) (mp_2)))) X_2 ) ”
  &&  “ (0 < mp_2) ”
  &&  “ (mp_2 <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp_2 + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0_2 )
  **  ((period) # Int  |-> mp_2))
  -*
  (EX (mp: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit B)) (f) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)))
.

Definition critical_factorization_low_level_spec_entail_long_needle_bind_spec :=
forall (C: Type) (needle0: (@list Z)) (n0: Z) (X: (C -> (unit -> Prop))) (f: ((Z * Z) -> (@ MonadErr.M  unit C))) (needle: Z) (needle_len: Z) (period: Z) ,
  (“ ((@safeExec unit C) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) C) ((critical_factorization_prog (needle0))) (f)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_))
|--
EX (needle0_2: (@list Z)) (n0_2: Z) (X_2: ((Z * Z) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0_2)) X_2 ) ”
  &&  “ (needle_len = n0_2) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0_2 )
  **  ((period) # Int  |->_))
  **
  (ALL (retval: Z),
  (EX (mp_2: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * Z)) (((@maketuple Z Z) (retval) (mp_2)))) X_2 ) ”
  &&  “ (0 < mp_2) ”
  &&  “ (mp_2 <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp_2 + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0_2 )
  **  ((period) # Int  |-> mp_2))
  -*
  (EX (mp: Z) ,
  “ ((@safeExec unit C) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit C)) (f) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (retval) (mp)) ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)))
.

Module Type VC_Correct.


Axiom proof_of_critical_factorization_safety_wit_1 : critical_factorization_safety_wit_1.
Axiom proof_of_critical_factorization_safety_wit_2 : critical_factorization_safety_wit_2.
Axiom proof_of_critical_factorization_safety_wit_3 : critical_factorization_safety_wit_3.
Axiom proof_of_critical_factorization_safety_wit_4 : critical_factorization_safety_wit_4.
Axiom proof_of_critical_factorization_safety_wit_5 : critical_factorization_safety_wit_5.
Axiom proof_of_critical_factorization_safety_wit_6 : critical_factorization_safety_wit_6.
Axiom proof_of_critical_factorization_safety_wit_7 : critical_factorization_safety_wit_7.
Axiom proof_of_critical_factorization_safety_wit_8 : critical_factorization_safety_wit_8.
Axiom proof_of_critical_factorization_safety_wit_9 : critical_factorization_safety_wit_9.
Axiom proof_of_critical_factorization_safety_wit_10 : critical_factorization_safety_wit_10.
Axiom proof_of_critical_factorization_safety_wit_11 : critical_factorization_safety_wit_11.
Axiom proof_of_critical_factorization_safety_wit_12 : critical_factorization_safety_wit_12.
Axiom proof_of_critical_factorization_safety_wit_13 : critical_factorization_safety_wit_13.
Axiom proof_of_critical_factorization_safety_wit_14 : critical_factorization_safety_wit_14.
Axiom proof_of_critical_factorization_safety_wit_15 : critical_factorization_safety_wit_15.
Axiom proof_of_critical_factorization_safety_wit_16 : critical_factorization_safety_wit_16.
Axiom proof_of_critical_factorization_safety_wit_17 : critical_factorization_safety_wit_17.
Axiom proof_of_critical_factorization_safety_wit_18 : critical_factorization_safety_wit_18.
Axiom proof_of_critical_factorization_safety_wit_19 : critical_factorization_safety_wit_19.
Axiom proof_of_critical_factorization_safety_wit_20 : critical_factorization_safety_wit_20.
Axiom proof_of_critical_factorization_safety_wit_21 : critical_factorization_safety_wit_21.
Axiom proof_of_critical_factorization_safety_wit_22 : critical_factorization_safety_wit_22.
Axiom proof_of_critical_factorization_safety_wit_23 : critical_factorization_safety_wit_23.
Axiom proof_of_critical_factorization_safety_wit_24 : critical_factorization_safety_wit_24.
Axiom proof_of_critical_factorization_safety_wit_25 : critical_factorization_safety_wit_25.
Axiom proof_of_critical_factorization_safety_wit_26 : critical_factorization_safety_wit_26.
Axiom proof_of_critical_factorization_safety_wit_27 : critical_factorization_safety_wit_27.
Axiom proof_of_critical_factorization_safety_wit_28 : critical_factorization_safety_wit_28.
Axiom proof_of_critical_factorization_safety_wit_29 : critical_factorization_safety_wit_29.
Axiom proof_of_critical_factorization_safety_wit_30 : critical_factorization_safety_wit_30.
Axiom proof_of_critical_factorization_safety_wit_31 : critical_factorization_safety_wit_31.
Axiom proof_of_critical_factorization_safety_wit_32 : critical_factorization_safety_wit_32.
Axiom proof_of_critical_factorization_safety_wit_33 : critical_factorization_safety_wit_33.
Axiom proof_of_critical_factorization_safety_wit_34 : critical_factorization_safety_wit_34.
Axiom proof_of_critical_factorization_safety_wit_35 : critical_factorization_safety_wit_35.
Axiom proof_of_critical_factorization_safety_wit_36 : critical_factorization_safety_wit_36.
Axiom proof_of_critical_factorization_safety_wit_37 : critical_factorization_safety_wit_37.
Axiom proof_of_critical_factorization_safety_wit_38 : critical_factorization_safety_wit_38.
Axiom proof_of_critical_factorization_safety_wit_39 : critical_factorization_safety_wit_39.
Axiom proof_of_critical_factorization_safety_wit_40 : critical_factorization_safety_wit_40.
Axiom proof_of_critical_factorization_safety_wit_41 : critical_factorization_safety_wit_41.
Axiom proof_of_critical_factorization_safety_wit_42 : critical_factorization_safety_wit_42.
Axiom proof_of_critical_factorization_entail_wit_1 : critical_factorization_entail_wit_1.
Axiom proof_of_critical_factorization_entail_wit_2_1 : critical_factorization_entail_wit_2_1.
Axiom proof_of_critical_factorization_entail_wit_2_2 : critical_factorization_entail_wit_2_2.
Axiom proof_of_critical_factorization_entail_wit_2_3 : critical_factorization_entail_wit_2_3.
Axiom proof_of_critical_factorization_entail_wit_2_4 : critical_factorization_entail_wit_2_4.
Axiom proof_of_critical_factorization_entail_wit_3 : critical_factorization_entail_wit_3.
Axiom proof_of_critical_factorization_entail_wit_4_1 : critical_factorization_entail_wit_4_1.
Axiom proof_of_critical_factorization_entail_wit_4_2 : critical_factorization_entail_wit_4_2.
Axiom proof_of_critical_factorization_entail_wit_4_3 : critical_factorization_entail_wit_4_3.
Axiom proof_of_critical_factorization_entail_wit_4_4 : critical_factorization_entail_wit_4_4.
Axiom proof_of_critical_factorization_return_wit_1 : critical_factorization_return_wit_1.
Axiom proof_of_critical_factorization_return_wit_2 : critical_factorization_return_wit_2.
Axiom proof_of_critical_factorization_partial_solve_wit_1 : critical_factorization_partial_solve_wit_1.
Axiom proof_of_critical_factorization_partial_solve_wit_2 : critical_factorization_partial_solve_wit_2.
Axiom proof_of_critical_factorization_partial_solve_wit_3 : critical_factorization_partial_solve_wit_3.
Axiom proof_of_critical_factorization_partial_solve_wit_4 : critical_factorization_partial_solve_wit_4.
Axiom proof_of_two_way_short_needle_safety_wit_1 : two_way_short_needle_safety_wit_1.
Axiom proof_of_two_way_short_needle_safety_wit_2 : two_way_short_needle_safety_wit_2.
Axiom proof_of_two_way_short_needle_safety_wit_3 : two_way_short_needle_safety_wit_3.
Axiom proof_of_two_way_short_needle_safety_wit_4 : two_way_short_needle_safety_wit_4.
Axiom proof_of_two_way_short_needle_safety_wit_5 : two_way_short_needle_safety_wit_5.
Axiom proof_of_two_way_short_needle_safety_wit_6 : two_way_short_needle_safety_wit_6.
Axiom proof_of_two_way_short_needle_safety_wit_7 : two_way_short_needle_safety_wit_7.
Axiom proof_of_two_way_short_needle_safety_wit_8 : two_way_short_needle_safety_wit_8.
Axiom proof_of_two_way_short_needle_safety_wit_9 : two_way_short_needle_safety_wit_9.
Axiom proof_of_two_way_short_needle_safety_wit_10 : two_way_short_needle_safety_wit_10.
Axiom proof_of_two_way_short_needle_safety_wit_11 : two_way_short_needle_safety_wit_11.
Axiom proof_of_two_way_short_needle_safety_wit_12 : two_way_short_needle_safety_wit_12.
Axiom proof_of_two_way_short_needle_safety_wit_13 : two_way_short_needle_safety_wit_13.
Axiom proof_of_two_way_short_needle_safety_wit_14 : two_way_short_needle_safety_wit_14.
Axiom proof_of_two_way_short_needle_safety_wit_15 : two_way_short_needle_safety_wit_15.
Axiom proof_of_two_way_short_needle_safety_wit_16 : two_way_short_needle_safety_wit_16.
Axiom proof_of_two_way_short_needle_safety_wit_17 : two_way_short_needle_safety_wit_17.
Axiom proof_of_two_way_short_needle_safety_wit_18 : two_way_short_needle_safety_wit_18.
Axiom proof_of_two_way_short_needle_safety_wit_19 : two_way_short_needle_safety_wit_19.
Axiom proof_of_two_way_short_needle_safety_wit_20 : two_way_short_needle_safety_wit_20.
Axiom proof_of_two_way_short_needle_safety_wit_21 : two_way_short_needle_safety_wit_21.
Axiom proof_of_two_way_short_needle_safety_wit_22 : two_way_short_needle_safety_wit_22.
Axiom proof_of_two_way_short_needle_safety_wit_23 : two_way_short_needle_safety_wit_23.
Axiom proof_of_two_way_short_needle_safety_wit_24 : two_way_short_needle_safety_wit_24.
Axiom proof_of_two_way_short_needle_safety_wit_25 : two_way_short_needle_safety_wit_25.
Axiom proof_of_two_way_short_needle_safety_wit_26 : two_way_short_needle_safety_wit_26.
Axiom proof_of_two_way_short_needle_safety_wit_27 : two_way_short_needle_safety_wit_27.
Axiom proof_of_two_way_short_needle_safety_wit_28 : two_way_short_needle_safety_wit_28.
Axiom proof_of_two_way_short_needle_safety_wit_29 : two_way_short_needle_safety_wit_29.
Axiom proof_of_two_way_short_needle_safety_wit_30 : two_way_short_needle_safety_wit_30.
Axiom proof_of_two_way_short_needle_safety_wit_31 : two_way_short_needle_safety_wit_31.
Axiom proof_of_two_way_short_needle_safety_wit_32 : two_way_short_needle_safety_wit_32.
Axiom proof_of_two_way_short_needle_safety_wit_33 : two_way_short_needle_safety_wit_33.
Axiom proof_of_two_way_short_needle_safety_wit_34 : two_way_short_needle_safety_wit_34.
Axiom proof_of_two_way_short_needle_safety_wit_35 : two_way_short_needle_safety_wit_35.
Axiom proof_of_two_way_short_needle_safety_wit_36 : two_way_short_needle_safety_wit_36.
Axiom proof_of_two_way_short_needle_safety_wit_37 : two_way_short_needle_safety_wit_37.
Axiom proof_of_two_way_short_needle_safety_wit_38 : two_way_short_needle_safety_wit_38.
Axiom proof_of_two_way_short_needle_safety_wit_39 : two_way_short_needle_safety_wit_39.
Axiom proof_of_two_way_short_needle_safety_wit_40 : two_way_short_needle_safety_wit_40.
Axiom proof_of_two_way_short_needle_safety_wit_41 : two_way_short_needle_safety_wit_41.
Axiom proof_of_two_way_short_needle_safety_wit_42 : two_way_short_needle_safety_wit_42.
Axiom proof_of_two_way_short_needle_safety_wit_43 : two_way_short_needle_safety_wit_43.
Axiom proof_of_two_way_short_needle_safety_wit_44 : two_way_short_needle_safety_wit_44.
Axiom proof_of_two_way_short_needle_safety_wit_45 : two_way_short_needle_safety_wit_45.
Axiom proof_of_two_way_short_needle_safety_wit_46 : two_way_short_needle_safety_wit_46.
Axiom proof_of_two_way_short_needle_safety_wit_47 : two_way_short_needle_safety_wit_47.
Axiom proof_of_two_way_short_needle_safety_wit_48 : two_way_short_needle_safety_wit_48.
Axiom proof_of_two_way_short_needle_safety_wit_49 : two_way_short_needle_safety_wit_49.
Axiom proof_of_two_way_short_needle_safety_wit_50 : two_way_short_needle_safety_wit_50.
Axiom proof_of_two_way_short_needle_safety_wit_51 : two_way_short_needle_safety_wit_51.
Axiom proof_of_two_way_short_needle_safety_wit_52 : two_way_short_needle_safety_wit_52.
Axiom proof_of_two_way_short_needle_safety_wit_53 : two_way_short_needle_safety_wit_53.
Axiom proof_of_two_way_short_needle_safety_wit_54 : two_way_short_needle_safety_wit_54.
Axiom proof_of_two_way_short_needle_safety_wit_55 : two_way_short_needle_safety_wit_55.
Axiom proof_of_two_way_short_needle_safety_wit_56 : two_way_short_needle_safety_wit_56.
Axiom proof_of_two_way_short_needle_safety_wit_57 : two_way_short_needle_safety_wit_57.
Axiom proof_of_two_way_short_needle_safety_wit_58 : two_way_short_needle_safety_wit_58.
Axiom proof_of_two_way_short_needle_safety_wit_59 : two_way_short_needle_safety_wit_59.
Axiom proof_of_two_way_short_needle_safety_wit_60 : two_way_short_needle_safety_wit_60.
Axiom proof_of_two_way_short_needle_safety_wit_61 : two_way_short_needle_safety_wit_61.
Axiom proof_of_two_way_short_needle_safety_wit_62 : two_way_short_needle_safety_wit_62.
Axiom proof_of_two_way_short_needle_safety_wit_63 : two_way_short_needle_safety_wit_63.
Axiom proof_of_two_way_short_needle_safety_wit_64 : two_way_short_needle_safety_wit_64.
Axiom proof_of_two_way_short_needle_safety_wit_65 : two_way_short_needle_safety_wit_65.
Axiom proof_of_two_way_short_needle_safety_wit_66 : two_way_short_needle_safety_wit_66.
Axiom proof_of_two_way_short_needle_safety_wit_67 : two_way_short_needle_safety_wit_67.
Axiom proof_of_two_way_short_needle_safety_wit_68 : two_way_short_needle_safety_wit_68.
Axiom proof_of_two_way_short_needle_safety_wit_69 : two_way_short_needle_safety_wit_69.
Axiom proof_of_two_way_short_needle_safety_wit_70 : two_way_short_needle_safety_wit_70.
Axiom proof_of_two_way_short_needle_safety_wit_71 : two_way_short_needle_safety_wit_71.
Axiom proof_of_two_way_short_needle_safety_wit_72 : two_way_short_needle_safety_wit_72.
Axiom proof_of_two_way_short_needle_safety_wit_73 : two_way_short_needle_safety_wit_73.
Axiom proof_of_two_way_short_needle_safety_wit_74 : two_way_short_needle_safety_wit_74.
Axiom proof_of_two_way_short_needle_safety_wit_75 : two_way_short_needle_safety_wit_75.
Axiom proof_of_two_way_short_needle_safety_wit_76 : two_way_short_needle_safety_wit_76.
Axiom proof_of_two_way_short_needle_safety_wit_77 : two_way_short_needle_safety_wit_77.
Axiom proof_of_two_way_short_needle_safety_wit_78 : two_way_short_needle_safety_wit_78.
Axiom proof_of_two_way_short_needle_safety_wit_79 : two_way_short_needle_safety_wit_79.
Axiom proof_of_two_way_short_needle_safety_wit_80 : two_way_short_needle_safety_wit_80.
Axiom proof_of_two_way_short_needle_safety_wit_81 : two_way_short_needle_safety_wit_81.
Axiom proof_of_two_way_short_needle_safety_wit_82 : two_way_short_needle_safety_wit_82.
Axiom proof_of_two_way_short_needle_safety_wit_83 : two_way_short_needle_safety_wit_83.
Axiom proof_of_two_way_short_needle_safety_wit_84 : two_way_short_needle_safety_wit_84.
Axiom proof_of_two_way_short_needle_safety_wit_85 : two_way_short_needle_safety_wit_85.
Axiom proof_of_two_way_short_needle_entail_wit_1 : two_way_short_needle_entail_wit_1.
Axiom proof_of_two_way_short_needle_entail_wit_2_1 : two_way_short_needle_entail_wit_2_1.
Axiom proof_of_two_way_short_needle_entail_wit_2_2 : two_way_short_needle_entail_wit_2_2.
Axiom proof_of_two_way_short_needle_entail_wit_3 : two_way_short_needle_entail_wit_3.
Axiom proof_of_two_way_short_needle_entail_wit_4 : two_way_short_needle_entail_wit_4.
Axiom proof_of_two_way_short_needle_entail_wit_5 : two_way_short_needle_entail_wit_5.
Axiom proof_of_two_way_short_needle_entail_wit_6_1 : two_way_short_needle_entail_wit_6_1.
Axiom proof_of_two_way_short_needle_entail_wit_6_2 : two_way_short_needle_entail_wit_6_2.
Axiom proof_of_two_way_short_needle_entail_wit_7_1 : two_way_short_needle_entail_wit_7_1.
Axiom proof_of_two_way_short_needle_entail_wit_7_2 : two_way_short_needle_entail_wit_7_2.
Axiom proof_of_two_way_short_needle_entail_wit_8 : two_way_short_needle_entail_wit_8.
Axiom proof_of_two_way_short_needle_entail_wit_9 : two_way_short_needle_entail_wit_9.
Axiom proof_of_two_way_short_needle_entail_wit_10 : two_way_short_needle_entail_wit_10.
Axiom proof_of_two_way_short_needle_entail_wit_11 : two_way_short_needle_entail_wit_11.
Axiom proof_of_two_way_short_needle_entail_wit_12 : two_way_short_needle_entail_wit_12.
Axiom proof_of_two_way_short_needle_entail_wit_13 : two_way_short_needle_entail_wit_13.
Axiom proof_of_two_way_short_needle_entail_wit_14_1 : two_way_short_needle_entail_wit_14_1.
Axiom proof_of_two_way_short_needle_entail_wit_14_2 : two_way_short_needle_entail_wit_14_2.
Axiom proof_of_two_way_short_needle_return_wit_1 : two_way_short_needle_return_wit_1.
Axiom proof_of_two_way_short_needle_return_wit_2 : two_way_short_needle_return_wit_2.
Axiom proof_of_two_way_short_needle_return_wit_3 : two_way_short_needle_return_wit_3.
Axiom proof_of_two_way_short_needle_return_wit_4 : two_way_short_needle_return_wit_4.
Axiom proof_of_two_way_short_needle_return_wit_5 : two_way_short_needle_return_wit_5.
Axiom proof_of_two_way_short_needle_partial_solve_wit_1_pure : two_way_short_needle_partial_solve_wit_1_pure.
Axiom proof_of_two_way_short_needle_partial_solve_wit_1 : two_way_short_needle_partial_solve_wit_1.
Axiom proof_of_two_way_short_needle_partial_solve_wit_2 : two_way_short_needle_partial_solve_wit_2.
Axiom proof_of_two_way_short_needle_partial_solve_wit_3 : two_way_short_needle_partial_solve_wit_3.
Axiom proof_of_two_way_short_needle_partial_solve_wit_4 : two_way_short_needle_partial_solve_wit_4.
Axiom proof_of_two_way_short_needle_partial_solve_wit_5 : two_way_short_needle_partial_solve_wit_5.
Axiom proof_of_two_way_short_needle_partial_solve_wit_6 : two_way_short_needle_partial_solve_wit_6.
Axiom proof_of_two_way_short_needle_partial_solve_wit_7 : two_way_short_needle_partial_solve_wit_7.
Axiom proof_of_two_way_short_needle_partial_solve_wit_8 : two_way_short_needle_partial_solve_wit_8.
Axiom proof_of_two_way_short_needle_partial_solve_wit_9 : two_way_short_needle_partial_solve_wit_9.
Axiom proof_of_two_way_short_needle_partial_solve_wit_10 : two_way_short_needle_partial_solve_wit_10.
Axiom proof_of_two_way_short_needle_partial_solve_wit_11 : two_way_short_needle_partial_solve_wit_11.
Axiom proof_of_two_way_short_needle_partial_solve_wit_12 : two_way_short_needle_partial_solve_wit_12.
Axiom proof_of_two_way_short_needle_partial_solve_wit_13 : two_way_short_needle_partial_solve_wit_13.
Axiom proof_of_two_way_long_needle_safety_wit_1 : two_way_long_needle_safety_wit_1.
Axiom proof_of_two_way_long_needle_safety_wit_2 : two_way_long_needle_safety_wit_2.
Axiom proof_of_two_way_long_needle_safety_wit_3 : two_way_long_needle_safety_wit_3.
Axiom proof_of_two_way_long_needle_safety_wit_4 : two_way_long_needle_safety_wit_4.
Axiom proof_of_two_way_long_needle_safety_wit_5 : two_way_long_needle_safety_wit_5.
Axiom proof_of_two_way_long_needle_safety_wit_6 : two_way_long_needle_safety_wit_6.
Axiom proof_of_two_way_long_needle_safety_wit_7 : two_way_long_needle_safety_wit_7.
Axiom proof_of_two_way_long_needle_safety_wit_8 : two_way_long_needle_safety_wit_8.
Axiom proof_of_two_way_long_needle_safety_wit_9 : two_way_long_needle_safety_wit_9.
Axiom proof_of_two_way_long_needle_safety_wit_10 : two_way_long_needle_safety_wit_10.
Axiom proof_of_two_way_long_needle_safety_wit_11 : two_way_long_needle_safety_wit_11.
Axiom proof_of_two_way_long_needle_safety_wit_12 : two_way_long_needle_safety_wit_12.
Axiom proof_of_two_way_long_needle_safety_wit_13 : two_way_long_needle_safety_wit_13.
Axiom proof_of_two_way_long_needle_safety_wit_14 : two_way_long_needle_safety_wit_14.
Axiom proof_of_two_way_long_needle_safety_wit_15 : two_way_long_needle_safety_wit_15.
Axiom proof_of_two_way_long_needle_safety_wit_16 : two_way_long_needle_safety_wit_16.
Axiom proof_of_two_way_long_needle_safety_wit_17 : two_way_long_needle_safety_wit_17.
Axiom proof_of_two_way_long_needle_safety_wit_18 : two_way_long_needle_safety_wit_18.
Axiom proof_of_two_way_long_needle_safety_wit_19 : two_way_long_needle_safety_wit_19.
Axiom proof_of_two_way_long_needle_safety_wit_20 : two_way_long_needle_safety_wit_20.
Axiom proof_of_two_way_long_needle_safety_wit_21 : two_way_long_needle_safety_wit_21.
Axiom proof_of_two_way_long_needle_safety_wit_22 : two_way_long_needle_safety_wit_22.
Axiom proof_of_two_way_long_needle_safety_wit_23 : two_way_long_needle_safety_wit_23.
Axiom proof_of_two_way_long_needle_safety_wit_24 : two_way_long_needle_safety_wit_24.
Axiom proof_of_two_way_long_needle_safety_wit_25 : two_way_long_needle_safety_wit_25.
Axiom proof_of_two_way_long_needle_safety_wit_26 : two_way_long_needle_safety_wit_26.
Axiom proof_of_two_way_long_needle_safety_wit_27 : two_way_long_needle_safety_wit_27.
Axiom proof_of_two_way_long_needle_safety_wit_28 : two_way_long_needle_safety_wit_28.
Axiom proof_of_two_way_long_needle_safety_wit_29 : two_way_long_needle_safety_wit_29.
Axiom proof_of_two_way_long_needle_safety_wit_30 : two_way_long_needle_safety_wit_30.
Axiom proof_of_two_way_long_needle_safety_wit_31 : two_way_long_needle_safety_wit_31.
Axiom proof_of_two_way_long_needle_safety_wit_32 : two_way_long_needle_safety_wit_32.
Axiom proof_of_two_way_long_needle_safety_wit_33 : two_way_long_needle_safety_wit_33.
Axiom proof_of_two_way_long_needle_safety_wit_34 : two_way_long_needle_safety_wit_34.
Axiom proof_of_two_way_long_needle_safety_wit_35 : two_way_long_needle_safety_wit_35.
Axiom proof_of_two_way_long_needle_safety_wit_36 : two_way_long_needle_safety_wit_36.
Axiom proof_of_two_way_long_needle_safety_wit_37 : two_way_long_needle_safety_wit_37.
Axiom proof_of_two_way_long_needle_safety_wit_38 : two_way_long_needle_safety_wit_38.
Axiom proof_of_two_way_long_needle_safety_wit_39 : two_way_long_needle_safety_wit_39.
Axiom proof_of_two_way_long_needle_safety_wit_40 : two_way_long_needle_safety_wit_40.
Axiom proof_of_two_way_long_needle_safety_wit_41 : two_way_long_needle_safety_wit_41.
Axiom proof_of_two_way_long_needle_safety_wit_42 : two_way_long_needle_safety_wit_42.
Axiom proof_of_two_way_long_needle_safety_wit_43 : two_way_long_needle_safety_wit_43.
Axiom proof_of_two_way_long_needle_safety_wit_44 : two_way_long_needle_safety_wit_44.
Axiom proof_of_two_way_long_needle_safety_wit_45 : two_way_long_needle_safety_wit_45.
Axiom proof_of_two_way_long_needle_safety_wit_46 : two_way_long_needle_safety_wit_46.
Axiom proof_of_two_way_long_needle_safety_wit_47 : two_way_long_needle_safety_wit_47.
Axiom proof_of_two_way_long_needle_safety_wit_48 : two_way_long_needle_safety_wit_48.
Axiom proof_of_two_way_long_needle_safety_wit_49 : two_way_long_needle_safety_wit_49.
Axiom proof_of_two_way_long_needle_safety_wit_50 : two_way_long_needle_safety_wit_50.
Axiom proof_of_two_way_long_needle_safety_wit_51 : two_way_long_needle_safety_wit_51.
Axiom proof_of_two_way_long_needle_safety_wit_52 : two_way_long_needle_safety_wit_52.
Axiom proof_of_two_way_long_needle_safety_wit_53 : two_way_long_needle_safety_wit_53.
Axiom proof_of_two_way_long_needle_safety_wit_54 : two_way_long_needle_safety_wit_54.
Axiom proof_of_two_way_long_needle_safety_wit_55 : two_way_long_needle_safety_wit_55.
Axiom proof_of_two_way_long_needle_safety_wit_56 : two_way_long_needle_safety_wit_56.
Axiom proof_of_two_way_long_needle_safety_wit_57 : two_way_long_needle_safety_wit_57.
Axiom proof_of_two_way_long_needle_safety_wit_58 : two_way_long_needle_safety_wit_58.
Axiom proof_of_two_way_long_needle_safety_wit_59 : two_way_long_needle_safety_wit_59.
Axiom proof_of_two_way_long_needle_safety_wit_60 : two_way_long_needle_safety_wit_60.
Axiom proof_of_two_way_long_needle_safety_wit_61 : two_way_long_needle_safety_wit_61.
Axiom proof_of_two_way_long_needle_safety_wit_62 : two_way_long_needle_safety_wit_62.
Axiom proof_of_two_way_long_needle_safety_wit_63 : two_way_long_needle_safety_wit_63.
Axiom proof_of_two_way_long_needle_safety_wit_64 : two_way_long_needle_safety_wit_64.
Axiom proof_of_two_way_long_needle_safety_wit_65 : two_way_long_needle_safety_wit_65.
Axiom proof_of_two_way_long_needle_safety_wit_66 : two_way_long_needle_safety_wit_66.
Axiom proof_of_two_way_long_needle_safety_wit_67 : two_way_long_needle_safety_wit_67.
Axiom proof_of_two_way_long_needle_safety_wit_68 : two_way_long_needle_safety_wit_68.
Axiom proof_of_two_way_long_needle_safety_wit_69 : two_way_long_needle_safety_wit_69.
Axiom proof_of_two_way_long_needle_safety_wit_70 : two_way_long_needle_safety_wit_70.
Axiom proof_of_two_way_long_needle_safety_wit_71 : two_way_long_needle_safety_wit_71.
Axiom proof_of_two_way_long_needle_safety_wit_72 : two_way_long_needle_safety_wit_72.
Axiom proof_of_two_way_long_needle_safety_wit_73 : two_way_long_needle_safety_wit_73.
Axiom proof_of_two_way_long_needle_safety_wit_74 : two_way_long_needle_safety_wit_74.
Axiom proof_of_two_way_long_needle_safety_wit_75 : two_way_long_needle_safety_wit_75.
Axiom proof_of_two_way_long_needle_safety_wit_76 : two_way_long_needle_safety_wit_76.
Axiom proof_of_two_way_long_needle_safety_wit_77 : two_way_long_needle_safety_wit_77.
Axiom proof_of_two_way_long_needle_safety_wit_78 : two_way_long_needle_safety_wit_78.
Axiom proof_of_two_way_long_needle_safety_wit_79 : two_way_long_needle_safety_wit_79.
Axiom proof_of_two_way_long_needle_safety_wit_80 : two_way_long_needle_safety_wit_80.
Axiom proof_of_two_way_long_needle_safety_wit_81 : two_way_long_needle_safety_wit_81.
Axiom proof_of_two_way_long_needle_safety_wit_82 : two_way_long_needle_safety_wit_82.
Axiom proof_of_two_way_long_needle_safety_wit_83 : two_way_long_needle_safety_wit_83.
Axiom proof_of_two_way_long_needle_safety_wit_84 : two_way_long_needle_safety_wit_84.
Axiom proof_of_two_way_long_needle_safety_wit_85 : two_way_long_needle_safety_wit_85.
Axiom proof_of_two_way_long_needle_safety_wit_86 : two_way_long_needle_safety_wit_86.
Axiom proof_of_two_way_long_needle_safety_wit_87 : two_way_long_needle_safety_wit_87.
Axiom proof_of_two_way_long_needle_safety_wit_88 : two_way_long_needle_safety_wit_88.
Axiom proof_of_two_way_long_needle_safety_wit_89 : two_way_long_needle_safety_wit_89.
Axiom proof_of_two_way_long_needle_safety_wit_90 : two_way_long_needle_safety_wit_90.
Axiom proof_of_two_way_long_needle_safety_wit_91 : two_way_long_needle_safety_wit_91.
Axiom proof_of_two_way_long_needle_safety_wit_92 : two_way_long_needle_safety_wit_92.
Axiom proof_of_two_way_long_needle_safety_wit_93 : two_way_long_needle_safety_wit_93.
Axiom proof_of_two_way_long_needle_safety_wit_94 : two_way_long_needle_safety_wit_94.
Axiom proof_of_two_way_long_needle_safety_wit_95 : two_way_long_needle_safety_wit_95.
Axiom proof_of_two_way_long_needle_safety_wit_96 : two_way_long_needle_safety_wit_96.
Axiom proof_of_two_way_long_needle_safety_wit_97 : two_way_long_needle_safety_wit_97.
Axiom proof_of_two_way_long_needle_safety_wit_98 : two_way_long_needle_safety_wit_98.
Axiom proof_of_two_way_long_needle_safety_wit_99 : two_way_long_needle_safety_wit_99.
Axiom proof_of_two_way_long_needle_safety_wit_100 : two_way_long_needle_safety_wit_100.
Axiom proof_of_two_way_long_needle_safety_wit_101 : two_way_long_needle_safety_wit_101.
Axiom proof_of_two_way_long_needle_safety_wit_102 : two_way_long_needle_safety_wit_102.
Axiom proof_of_two_way_long_needle_safety_wit_103 : two_way_long_needle_safety_wit_103.
Axiom proof_of_two_way_long_needle_safety_wit_104 : two_way_long_needle_safety_wit_104.
Axiom proof_of_two_way_long_needle_safety_wit_105 : two_way_long_needle_safety_wit_105.
Axiom proof_of_two_way_long_needle_safety_wit_106 : two_way_long_needle_safety_wit_106.
Axiom proof_of_two_way_long_needle_safety_wit_107 : two_way_long_needle_safety_wit_107.
Axiom proof_of_two_way_long_needle_safety_wit_108 : two_way_long_needle_safety_wit_108.
Axiom proof_of_two_way_long_needle_safety_wit_109 : two_way_long_needle_safety_wit_109.
Axiom proof_of_two_way_long_needle_safety_wit_110 : two_way_long_needle_safety_wit_110.
Axiom proof_of_two_way_long_needle_safety_wit_111 : two_way_long_needle_safety_wit_111.
Axiom proof_of_two_way_long_needle_entail_wit_1 : two_way_long_needle_entail_wit_1.
Axiom proof_of_two_way_long_needle_entail_wit_2 : two_way_long_needle_entail_wit_2.
Axiom proof_of_two_way_long_needle_entail_wit_3 : two_way_long_needle_entail_wit_3.
Axiom proof_of_two_way_long_needle_entail_wit_4 : two_way_long_needle_entail_wit_4.
Axiom proof_of_two_way_long_needle_entail_wit_5 : two_way_long_needle_entail_wit_5.
Axiom proof_of_two_way_long_needle_entail_wit_6 : two_way_long_needle_entail_wit_6.
Axiom proof_of_two_way_long_needle_entail_wit_7 : two_way_long_needle_entail_wit_7.
Axiom proof_of_two_way_long_needle_entail_wit_8 : two_way_long_needle_entail_wit_8.
Axiom proof_of_two_way_long_needle_entail_wit_9 : two_way_long_needle_entail_wit_9.
Axiom proof_of_two_way_long_needle_entail_wit_10_1 : two_way_long_needle_entail_wit_10_1.
Axiom proof_of_two_way_long_needle_entail_wit_10_2 : two_way_long_needle_entail_wit_10_2.
Axiom proof_of_two_way_long_needle_entail_wit_10_3 : two_way_long_needle_entail_wit_10_3.
Axiom proof_of_two_way_long_needle_entail_wit_11 : two_way_long_needle_entail_wit_11.
Axiom proof_of_two_way_long_needle_entail_wit_12_1 : two_way_long_needle_entail_wit_12_1.
Axiom proof_of_two_way_long_needle_entail_wit_12_2 : two_way_long_needle_entail_wit_12_2.
Axiom proof_of_two_way_long_needle_entail_wit_13 : two_way_long_needle_entail_wit_13.
Axiom proof_of_two_way_long_needle_entail_wit_14 : two_way_long_needle_entail_wit_14.
Axiom proof_of_two_way_long_needle_entail_wit_15 : two_way_long_needle_entail_wit_15.
Axiom proof_of_two_way_long_needle_entail_wit_16 : two_way_long_needle_entail_wit_16.
Axiom proof_of_two_way_long_needle_entail_wit_17_1 : two_way_long_needle_entail_wit_17_1.
Axiom proof_of_two_way_long_needle_entail_wit_17_2 : two_way_long_needle_entail_wit_17_2.
Axiom proof_of_two_way_long_needle_entail_wit_17_3 : two_way_long_needle_entail_wit_17_3.
Axiom proof_of_two_way_long_needle_entail_wit_18_1 : two_way_long_needle_entail_wit_18_1.
Axiom proof_of_two_way_long_needle_entail_wit_18_2 : two_way_long_needle_entail_wit_18_2.
Axiom proof_of_two_way_long_needle_entail_wit_19 : two_way_long_needle_entail_wit_19.
Axiom proof_of_two_way_long_needle_entail_wit_20 : two_way_long_needle_entail_wit_20.
Axiom proof_of_two_way_long_needle_entail_wit_21 : two_way_long_needle_entail_wit_21.
Axiom proof_of_two_way_long_needle_entail_wit_22 : two_way_long_needle_entail_wit_22.
Axiom proof_of_two_way_long_needle_entail_wit_23 : two_way_long_needle_entail_wit_23.
Axiom proof_of_two_way_long_needle_entail_wit_24 : two_way_long_needle_entail_wit_24.
Axiom proof_of_two_way_long_needle_entail_wit_25 : two_way_long_needle_entail_wit_25.
Axiom proof_of_two_way_long_needle_entail_wit_26_1 : two_way_long_needle_entail_wit_26_1.
Axiom proof_of_two_way_long_needle_entail_wit_26_2 : two_way_long_needle_entail_wit_26_2.
Axiom proof_of_two_way_long_needle_entail_wit_26_3 : two_way_long_needle_entail_wit_26_3.
Axiom proof_of_two_way_long_needle_return_wit_1 : two_way_long_needle_return_wit_1.
Axiom proof_of_two_way_long_needle_return_wit_2 : two_way_long_needle_return_wit_2.
Axiom proof_of_two_way_long_needle_return_wit_3 : two_way_long_needle_return_wit_3.
Axiom proof_of_two_way_long_needle_return_wit_4 : two_way_long_needle_return_wit_4.
Axiom proof_of_two_way_long_needle_partial_solve_wit_1_pure : two_way_long_needle_partial_solve_wit_1_pure.
Axiom proof_of_two_way_long_needle_partial_solve_wit_1 : two_way_long_needle_partial_solve_wit_1.
Axiom proof_of_two_way_long_needle_partial_solve_wit_2 : two_way_long_needle_partial_solve_wit_2.
Axiom proof_of_two_way_long_needle_partial_solve_wit_3 : two_way_long_needle_partial_solve_wit_3.
Axiom proof_of_two_way_long_needle_partial_solve_wit_4 : two_way_long_needle_partial_solve_wit_4.
Axiom proof_of_two_way_long_needle_partial_solve_wit_5 : two_way_long_needle_partial_solve_wit_5.
Axiom proof_of_two_way_long_needle_partial_solve_wit_6 : two_way_long_needle_partial_solve_wit_6.
Axiom proof_of_two_way_long_needle_partial_solve_wit_7 : two_way_long_needle_partial_solve_wit_7.
Axiom proof_of_two_way_long_needle_partial_solve_wit_8 : two_way_long_needle_partial_solve_wit_8.
Axiom proof_of_two_way_long_needle_partial_solve_wit_9 : two_way_long_needle_partial_solve_wit_9.
Axiom proof_of_two_way_long_needle_partial_solve_wit_10 : two_way_long_needle_partial_solve_wit_10.
Axiom proof_of_two_way_long_needle_partial_solve_wit_11 : two_way_long_needle_partial_solve_wit_11.
Axiom proof_of_two_way_long_needle_partial_solve_wit_12 : two_way_long_needle_partial_solve_wit_12.
Axiom proof_of_two_way_long_needle_partial_solve_wit_13 : two_way_long_needle_partial_solve_wit_13.
Axiom proof_of_two_way_long_needle_partial_solve_wit_14 : two_way_long_needle_partial_solve_wit_14.
Axiom proof_of_two_way_long_needle_low_level_spec_entail_high_level_spec : two_way_long_needle_low_level_spec_entail_high_level_spec.
Axiom proof_of_two_way_short_needle_low_level_spec_entail_high_level_spec : two_way_short_needle_low_level_spec_entail_high_level_spec.
Axiom proof_of_critical_factorization_low_level_spec_entail_bind_spec : critical_factorization_low_level_spec_entail_bind_spec.
Axiom proof_of_critical_factorization_low_level_spec_entail_long_needle_bind_spec : critical_factorization_low_level_spec_entail_long_needle_bind_spec.

End VC_Correct.
