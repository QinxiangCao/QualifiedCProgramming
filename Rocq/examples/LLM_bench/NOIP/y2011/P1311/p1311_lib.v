From Stdlib Require Import ZArith List Bool.
Import ListNotations.
Open Scope Z_scope.
Definition p1311_get (i:Z) (a:list Z) : Z := nth (Z.to_nat i) a 0.
Definition p1311_indices (lo hi:Z) : list Z := map Z.of_nat (seq (Z.to_nat lo) (Z.to_nat (hi-lo))).
Definition p1311_count (a:list Z) (lo hi color:Z) : Z := Z.of_nat (length (filter (fun j => Z.eqb (p1311_get j a) color) (p1311_indices lo hi))).
Definition p1311_cheap (b:list Z) (p lo hi:Z) : bool := existsb (fun j => Z.leb (p1311_get j b) p) (p1311_indices lo hi).
Definition p1311_pairs (a b:list Z) (p done:Z) : Z :=
 fold_right Z.add 0 (map (fun j => Z.of_nat (length (filter (fun i => andb (Z.eqb (p1311_get i a) (p1311_get j a)) (p1311_cheap b p i (j+1))) (p1311_indices 0 j)))) (p1311_indices 0 done)).
Definition p1311_pre (a b:list Z) (n k p:Z) : Prop :=
 2<=n<=200000 /\ 1<=k<=50 /\ 0<=p<=100 /\
 Z.of_nat(length a)=n /\ Z.of_nat(length b)=n /\
 (forall j, 0<=j<n -> 0<=p1311_get j a<k /\ 0<=p1311_get j b<=100).
Definition p1311_last (b:list Z) (p done last:Z) : Prop :=
 -1<=last<done /\ (last = -1 \/ (0<=last /\ p1311_get last b<=p)) /\
 (forall j, last<j<done -> p<p1311_get j b).
Definition p1311_tables (a totals bad:list Z) (k done last:Z) : Prop :=
 forall c, 0<=c<k -> p1311_get c totals=p1311_count a 0 done c /\
 p1311_get c bad=p1311_count a (last+1) done c /\
 0<=p1311_get c bad<=p1311_get c totals /\ p1311_get c totals<=done.
Definition p1311_reset (a totals bad:list Z) (k done cut:Z) : Prop :=
 forall c, 0<=c<k -> p1311_get c totals=p1311_count a 0 done c /\
 0<=p1311_get c totals<=done /\
 (c<cut -> p1311_get c bad=0) /\ (cut<=c -> 0<=p1311_get c bad<=done).
Definition p1311_zero (totals bad:list Z) (done:Z) : Prop :=
 forall c, 0<=c<done -> p1311_get c totals=0 /\ p1311_get c bad=0.
