From Stdlib Require Export ZArith List Relations Relation_Operators.
From AUXLib Require Export ListLib.
From SumLib Require Export SumLib.
Require Export SimpleC.EE.LLM_bench.Algorithms.modular_power.modular_power_lib.
Import ListNotations.
Local Open Scope Z_scope.

(** Actual singing semantics; all streets use zero-based lists and one-based
    house numbers. The scratch arrays do not occur in this specification. *)
Definition BirdSinging (n : Z) (a b : list Z) : Prop :=
  exists l x r,
    1 <= l <= x /\ x <= r <= n /\
    Zlength a = n /\ Zlength b = n /\
    forall i, 1 <= i <= n ->
      Znth (i-1) b 0 =
      if andb (l <=? i) (i <=? r) then x else Znth (i-1) a 0.

Definition BirdPre (n p : Z) (a : list Z) : Prop :=
  1 <= n <= 5000 /\ 1 <= p <= 1000000006 /\
  Zlength a = n /\ Forall (fun x => 0 <= x < n+1) a.

Definition BirdEchoSum (a : list Z) (n p : Z) : Z :=
  Sum.sum
    (fun b : list Z =>
      (Zlength b = n /\ Forall (fun x => 0 <= x < n+1) b) /\
      clos_refl_trans (list Z) (BirdSinging n) a b)
    (fun b => p ^ ListLib.sum b).

Definition BirdSpec (a : list Z) (n p out : Z) : Prop :=
  out = BirdEchoSum a n p mod 1000000007.

(** A reverse erasure removes a house whose remembered house lies strictly
    between its nearest surviving neighbours. This is a mathematical relation,
    not an executor. Leftmost selection canonically partitions complete streets
    by their last erased house; confluence and its singing equivalence remain
    proof obligations, not premises of BirdPre or the C contract. *)
Definition BirdErasable (m : Z) (b alive : list Z) (i : Z) : Prop :=
  In i alive /\ exists l r,
    (l = 0 \/ In l alive) /\ (r = m+1 \/ In r alive) /\
    l < i < r /\
    (forall j, In j alive -> l < j < r -> j = i) /\
    l < Znth (i-1) b 0 < r.

Definition BirdErase (m : Z) (b alive next : list Z) : Prop :=
  exists i, BirdErasable m b alive i /\ next = remove Z.eq_dec i alive.

Definition BirdLeftErase (m : Z) (b alive next : list Z) : Prop :=
  exists i, BirdErasable m b alive i /\
    (forall j, BirdErasable m b alive j -> i <= j) /\
    next = remove Z.eq_dec i alive.

Definition BirdLastPivot (m : Z) (b : list Z) (pivot : Z) : Prop :=
  1 <= pivot <= m /\
  clos_refl_trans (list Z) (BirdLeftErase m b) (Zrange 1 (m+1)) [pivot] /\
  BirdErasable m b [pivot] pivot.

Definition BirdPower (p exponent : Z) : Z :=
  (if 0 <=? exponent then p ^ exponent
   else (p ^ 1000000005 mod 1000000007) ^ (-exponent)) mod 1000000007.

Definition BirdNormalizedWeight (p : Z) (b : list Z) : Z :=
  BirdPower p (ListLib.sum b - Zlength b * (Zlength b+1) / 2).

Definition BirdPivotWeight (p m pivot : Z) : Z :=
  Sum.sum
    (fun b : list Z =>
      (Zlength b = m /\ Forall (fun x => 1 <= x < m+1) b) /\
      BirdLastPivot m b pivot)
    (BirdNormalizedWeight p).

Definition BirdCompleteWeight (p m : Z) : Z :=
  if m =? 0 then 1 else
  Sum.sum
    (fun b : list Z =>
      (Zlength b = m /\ Forall (fun x => 1 <= x < m+1) b) /\
      clos_refl_trans (list Z) (BirdErase m b) (Zrange 1 (m+1)) [])
    (BirdNormalizedWeight p) mod 1000000007.

Definition BirdChoiceWeight (p lo hi : Z) : Z :=
  Sum.sum (fun x => lo <= x < hi) (fun x => BirdPower p x).

Definition BirdPivotPartial (p m stop : Z) : Z :=
  Sum.sum (fun pivot => 1 <= pivot < stop)
    (fun pivot => BirdPivotWeight p m pivot) mod 1000000007.

Definition BirdWeightedPartial (p m stop : Z) : Z :=
  Sum.sum (fun pivot => 1 <= pivot < stop)
    (fun pivot => BirdPivotWeight p m pivot * BirdChoiceWeight p pivot (m+1))
    mod 1000000007.

Definition BirdLeftChoices (p m : Z) : Z :=
  Sum.sum (fun x => 0 <= x < m) (fun x => BirdPower p (-x))
    mod 1000000007.

Definition BirdPowers (p upto : Z) (ps ips sums : list Z) : Prop :=
  (forall k, 0 <= k < upto ->
    Znth k ps 0 = BirdPower p k /\
    Znth k ips 0 = BirdPower p (-k) /\
    Znth k sums 0 = BirdChoiceWeight p 1 (k+1) mod 1000000007 /\
    0 <= Znth k ps 0 < 1000000007 /\
    0 <= Znth k ips 0 < 1000000007 /\
    0 <= Znth k sums 0 < 1000000007).

(** Both completed rows and the pivot partition of the current row. The zero
    suffix excludes the active row. Entry zero is the empty complete street. *)
Definition BirdCompleteTable (p n row pivot : Z) (fs gs : list Z) : Prop :=
  Znth 0 fs 0 = 1 /\ Znth 0 gs 0 = 0 /\
  (forall m, 1 <= m < row ->
    Znth m fs 0 = BirdCompleteWeight p m /\
    Znth m gs 0 = BirdWeightedPartial p m (m+1)) /\
  (row <= n ->
    Znth row fs 0 = BirdPivotPartial p row pivot /\
    Znth row gs 0 = BirdWeightedPartial p row pivot) /\
  (forall m, row < m <= n+1 -> Znth m fs 0 = 0 /\ Znth m gs 0 = 0) /\
  (forall m, 0 <= m <= n+1 ->
    0 <= Znth m fs 0 < 1000000007 /\ 0 <= Znth m gs 0 < 1000000007).

(** Terminal walls of a prefix. The last real house must survive; at the final
    sentinel there is no such restriction. Values of all surviving houses equal
    the original memories. Each target is counted once, independently of how
    many singing or erasure histories witness it. *)
Definition BirdWallPrefix (a : list Z) (n endpoint : Z) (b : list Z) : Prop :=
  exists alive,
    clos_refl_trans (list Z) (BirdErase (Z.min endpoint n) b)
      (Zrange 1 (Z.min endpoint n+1)) alive /\
    (forall j, ~ BirdErasable (Z.min endpoint n) b alive j) /\
    (forall j, In j alive -> Znth (j-1) b 0 = Znth j a 0) /\
    (endpoint <= n -> In endpoint alive).

Definition BirdWallWeight (a : list Z) (n p endpoint : Z) : Z :=
  if endpoint =? 0 then 1 else
  Sum.sum
    (fun b : list Z =>
      (Zlength b = Z.min endpoint n /\ Forall (fun x => 0 <= x < n+1) b) /\
      BirdWallPrefix a n endpoint b)
    (BirdNormalizedWeight p) mod 1000000007.

Definition BirdWallCompatible (a : list Z) (n left right : Z) : Prop :=
  (left = 0 \/ Znth left a 0 <= left \/ right <= Znth left a 0) /\
  (n < right \/ right < Znth right a 0 \/ Znth right a 0 <= left).

(** Sum over the unique preceding terminal wall; endpoint's own weight is
    attached after all predecessors have been considered. *)
Definition BirdWallPartial (a : list Z) (n p endpoint stop : Z) : Z :=
  Sum.sum (fun j => 0 <= j < stop /\ BirdWallCompatible a n j endpoint)
    (fun j => BirdWallWeight a n p j * BirdCompleteWeight p (endpoint-j-1))
    mod 1000000007.

Definition BirdWallTable (a : list Z) (n p endpoint stop : Z) (ws : list Z) : Prop :=
  Znth 0 ws 0 = 1 /\
  (forall j, 1 <= j < endpoint -> Znth j ws 0 = BirdWallWeight a n p j) /\
  (endpoint <= n+1 -> Znth endpoint ws 0 = BirdWallPartial a n p endpoint stop) /\
  (forall j, endpoint < j <= n+1 -> Znth j ws 0 = 0) /\
  (forall j, 0 <= j <= n+1 -> 0 <= Znth j ws 0 < 1000000007).

From Stdlib Require Import Znumtheory Lia Psatz Sorting.Permutation.
From Stdlib Require Import Lia.
From Stdlib Require Import Ring.
From Stdlib Require Import Relations.Operators_Properties.
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import ZArith.Znumtheory.
From Stdlib Require Import Psatz.
From Stdlib Require Import Arith.Wf_nat.
From Stdlib Require Import Znumtheory Lia Sorting.Permutation.
From Stdlib Require Import Lia Classical Classical_Prop Znumtheory Sorting.Permutation Bool.Bool.
From Stdlib Require Import micromega.Psatz.
From Stdlib Require Import Sorting.Permutation micromega.Lia.
Require Import Stdlib.micromega.Psatz.
Lemma bird_trial_certificate__inverse_powers :
  forallb (fun d => negb (Z.eqb (1000000007 mod d) 0))
    (Zrange 2 31623) = true.
Proof.
vm_compute. reflexivity. Qed.
Lemma bird_small_nondivisor__inverse_powers : forall d,
  2 <= d <= 31622 -> ~ (d | 1000000007).
Proof.
intros d Hd Hdiv.
  pose proof bird_trial_certificate__inverse_powers as H.
  rewrite forallb_forall in H.
  specialize (H d).
  assert (Hin : In d (Zrange 2 31623)) by (apply In_Zrange; lia).
  specialize (H Hin).
  rewrite (Zdivide_mod _ _ Hdiv) in H. discriminate.
Qed.
Lemma bird_mod_prime__inverse_powers : prime 1000000007.
Proof.
apply (proj1 (prime_alt _)). split; [lia|].
  intros d Hd Hdiv. destruct Hdiv as [e He].
  assert (He2 : 2 <= e) by nia.
  destruct (Z_le_gt_dec d 31622).
  - apply (bird_small_nondivisor__inverse_powers d); [lia| exists e; exact He].
  - apply (bird_small_nondivisor__inverse_powers e); [nia| exists d; nia].
Qed.
Lemma prime_product_not_divisible__inverse_powers :
  forall p l,
    prime p ->
    Forall (fun x => 1 <= x < p) l ->
    ~ (p | fold_right Z.mul 1 l).
Proof.
intros p l Hp Hall.
  induction Hall as [|x l Hx Hall IH]; simpl.
  - intros [q Hq].
    pose proof (prime_ge_2 p Hp).
    destruct (Z_le_gt_dec q 0); nia.
  - intros Hdiv.
    apply prime_mult in Hdiv; [|exact Hp].
    destruct Hdiv as [Hxdiv|Hrest].
    + destruct Hxdiv as [q Hq].
      pose proof (prime_ge_2 p Hp).
      destruct (Z_le_gt_dec q 0); nia.
    + exact (IH Hrest).
Qed.
Lemma NoDup_map_Zof_nat_seq__inverse_powers :
  forall start len,
    NoDup (map Z.of_nat (seq start len)).
Proof.
intros.
  apply NoDup_map_NoDup_ForallPairs.
  - unfold ForallPairs. intros a b _ _ Heq.
    now apply Nat2Z.inj in Heq.
  - apply seq_NoDup.
Qed.
Lemma in_lucas_residues__inverse_powers :
  forall p x,
    1 < p ->
    In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) <->
    1 <= x < p.
Proof.
intros p x Hp.
  rewrite in_map_iff.
  split.
  - intros [n [Hx Hin]].
    subst x.
    apply in_seq in Hin.
    zify; lia.
  - intros Hx.
    exists (Z.to_nat x).
    split.
    + rewrite Z2Nat.id by lia. reflexivity.
    + apply in_seq. zify; lia.
Qed.
Lemma prime_mul_mod_cancel__inverse_powers :
  forall p a x y,
    prime p -> 0 < a < p -> 1 <= x < p -> 1 <= y < p ->
    (a * x) mod p = (a * y) mod p -> x = y.
Proof.
intros p a x y Hp Ha Hx Hy Heq.
  pose proof (prime_ge_2 p Hp) as Hp2.
  assert (Hdiv : (p | a * (x - y))).
  { apply Zmod_divide; [lia|].
    replace (a * (x - y)) with (a * x - a * y) by ring.
    rewrite Zminus_mod, Heq, Z.sub_diag.
    apply Z.mod_0_l; lia. }
  assert (Hrel : rel_prime p a).
  { apply rel_prime_sym.
    destruct Hp as [Hpgt Hall].
    apply Hall; lia. }
  pose proof (Gauss p a (x - y) Hdiv Hrel) as Hdivxy.
  destruct Hdivxy as [k Hk].
  assert (-p < x - y < p) by lia.
  subst.
  assert (-1 < k) by (apply (Zmult_lt_reg_r (-1) k p); lia).
  assert (k < 1) by (apply (Zmult_lt_reg_r k 1 p); lia).
  lia.
Qed.
Lemma prime_mul_residue_in_lucas_residues__inverse_powers :
  forall p a x,
    prime p -> 0 < a < p ->
    In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) ->
    In ((a * x) mod p)
      (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
intros p a x Hp Ha Hx.
  pose proof (prime_ge_2 p Hp) as Hp2.
  apply in_lucas_residues__inverse_powers; [lia|].
  apply in_lucas_residues__inverse_powers in Hx; [|lia].
  split.
  - assert (Hrel_pa : rel_prime p a).
    { apply rel_prime_sym.
      destruct Hp as [Hpgt Hall]. apply Hall; lia. }
    assert (Hrel_px : rel_prime p x).
    { apply rel_prime_sym.
      destruct Hp as [Hpgt Hall]. apply Hall; lia. }
    pose proof (rel_prime_mult p a x Hrel_pa Hrel_px) as Hrel_p_ax.
    pose proof (Zrel_prime_neq_mod_0 (a * x) p ltac:(lia)
      (rel_prime_sym _ _ Hrel_p_ax)) as Hnz.
    pose proof (Z.mod_pos_bound (a * x) p ltac:(lia)) as Hbound.
    lia.
  - apply Z.mod_pos_bound; lia.
Qed.
Lemma prime_mul_residue_preimage__inverse_powers :
  forall p a z,
    prime p -> 0 < a < p ->
    In z (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) ->
    exists x,
      (a * x) mod p = z /\
      In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
intros p a z Hp Ha Hz.
  pose proof (prime_ge_2 p Hp) as Hp2.
  assert (Hrel_ap : rel_prime a p).
  { destruct Hp as [Hpgt Hall]. apply Hall; lia. }
  pose proof (rel_prime_bezout a p Hrel_ap) as Hbez.
  destruct Hbez as [u v Huv].
  exists ((u * z) mod p).
  assert (Hzrange : 1 <= z < p).
  { apply in_lucas_residues__inverse_powers in Hz; lia. }
  assert (Hmap : (a * ((u * z) mod p)) mod p = z).
  { rewrite (Z.mul_mod_idemp_r a (u * z) p) by lia.
    replace (a * (u * z)) with ((u * a) * z) by ring.
    assert (((u * a) * z) mod p = z mod p).
    { replace (u * a) with (1 - v * p) by lia.
      replace ((1 - v * p) * z) with (z + (-v * z) * p) by ring.
      rewrite Z.mod_add by lia. reflexivity. }
    rewrite H.
    apply Z.mod_small; lia. }
  split; [exact Hmap|].
  apply in_lucas_residues__inverse_powers; [lia|].
  pose proof (Z.mod_pos_bound (u * z) p ltac:(lia)) as Hbound.
  split; [|lia].
  destruct (Z.eq_dec ((u * z) mod p) 0) as [Hzero|Hnz]; [|lia].
  rewrite Hzero in Hmap.
  rewrite Z.mul_0_r in Hmap.
  rewrite Z.mod_0_l in Hmap by lia.
  lia.
Qed.
Lemma lucas_residues_mul_permutation__inverse_powers :
  forall p a,
    prime p -> 0 < a < p ->
    Permutation
      (map (fun x => (a * x) mod p)
        (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))))
      (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
intros p a Hp Ha.
  pose proof (prime_ge_2 p Hp) as Hp2.
  apply NoDup_Permutation.
  - apply NoDup_map_NoDup_ForallPairs.
    + unfold ForallPairs. intros x y Hx Hy Heq.
      eapply prime_mul_mod_cancel__inverse_powers.
      * exact Hp.
      * exact Ha.
      * apply in_lucas_residues__inverse_powers in Hx; lia.
      * apply in_lucas_residues__inverse_powers in Hy; lia.
      * exact Heq.
    + apply NoDup_map_Zof_nat_seq__inverse_powers.
  - apply NoDup_map_Zof_nat_seq__inverse_powers.
  - intros z.
    rewrite in_map_iff.
    split.
    + intros [x [Hz Hx]].
      subst z.
      now apply prime_mul_residue_in_lucas_residues__inverse_powers.
    + intros Hz.
      destruct
        (prime_mul_residue_preimage__inverse_powers p a z Hp Ha Hz)
        as [x [Hmap Hx]].
      exists x. auto.
Qed.
Lemma fold_right_Zmul_permutation__inverse_powers :
  forall l1 l2,
    Permutation l1 l2 ->
    fold_right Z.mul 1 l1 = fold_right Z.mul 1 l2.
Proof.
intros l1 l2 Hperm.
  induction Hperm; simpl.
  - reflexivity.
  - now rewrite IHHperm.
  - ring.
  - congruence.
Qed.
Lemma fold_right_Zmul_map_mod__inverse_powers :
  forall p a l,
    p <> 0 ->
    fold_right Z.mul 1 (map (fun x => (a * x) mod p) l) mod p =
    (a ^ Z.of_nat (length l) * fold_right Z.mul 1 l) mod p.
Proof.
intros p a l Hp.
  induction l as [|x xs IH].
  - change (1 mod p = (a ^ 0 * 1) mod p).
    rewrite Z.pow_0_r. ring_simplify. reflexivity.
  - simpl.
    change (Z.pow_pos a (Pos.of_succ_nat (length xs))) with
      (a ^ Z.of_nat (S (length xs))).
    rewrite Nat2Z.inj_succ.
    rewrite Z.pow_succ_r by lia.
    rewrite <-
      (Z.mul_mod_idemp_r ((a * x) mod p)
        (fold_right Z.mul 1 (map (fun x0 => (a * x0) mod p) xs)) p)
      by exact Hp.
    rewrite IH.
    rewrite <-
      (Z.mul_mod (a * x) (a ^ Z.of_nat (length xs) *
        fold_right Z.mul 1 xs) p) by exact Hp.
    replace
      ((a * x) * (a ^ Z.of_nat (length xs) * fold_right Z.mul 1 xs))
      with
      ((a * a ^ Z.of_nat (length xs)) *
        (x * fold_right Z.mul 1 xs)) by ring.
    reflexivity.
Qed.
Lemma mod_eq_divide_sub__inverse_powers :
  forall p x y,
    p <> 0 -> x mod p = y mod p -> (p | x - y).
Proof.
intros p x y Hp Hxy.
  apply Zmod_divide; [exact Hp|].
  rewrite Zminus_mod, Hxy, Z.sub_diag.
  apply Z.mod_0_l; exact Hp.
Qed.
Lemma divide_sub_mod_eq_one__inverse_powers :
  forall p x,
    p <> 0 -> (p | x - 1) -> x mod p = 1 mod p.
Proof.
intros p x Hp Hdiv.
  destruct Hdiv as [k Hk].
  replace x with (1 + k * p) by lia.
  rewrite Z.mod_add by exact Hp.
  reflexivity.
Qed.
Lemma lucas_residues_length__inverse_powers :
  forall p,
    1 < p ->
    Z.of_nat (length (map Z.of_nat (seq 1 (Z.to_nat (p - 1))))) =
    p - 1.
Proof.
intros p Hp.
  rewrite length_map, length_seq.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.
Lemma fermat_little_prime__inverse_powers :
  forall p a,
    prime p -> 0 < a < p ->
    a ^ (p - 1) mod p = 1 mod p.
Proof.
intros p a Hp Ha.
  pose proof (prime_ge_2 p Hp) as Hp2.
  set (residues := map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
  set (P := fold_right Z.mul 1 residues).
  pose proof
    (lucas_residues_mul_permutation__inverse_powers p a Hp Ha)
    as Hperm.
  fold residues in Hperm.
  pose proof (fold_right_Zmul_permutation__inverse_powers _ _ Hperm)
    as Hprod_eq.
  pose proof (fold_right_Zmul_map_mod__inverse_powers p a residues
    ltac:(lia)) as Hmap_mod.
  rewrite Hprod_eq in Hmap_mod.
  assert (Hlength : Z.of_nat (length residues) = p - 1).
  { subst residues.
    apply lucas_residues_length__inverse_powers; lia. }
  rewrite Hlength in Hmap_mod.
  fold P in Hmap_mod.
  assert (Hmod : (a ^ (p - 1) * P) mod p = P mod p).
  { symmetry. exact Hmap_mod. }
  assert (Hdiv : (p | (a ^ (p - 1) - 1) * P)).
  { replace ((a ^ (p - 1) - 1) * P)
      with (a ^ (p - 1) * P - P) by ring.
    apply mod_eq_divide_sub__inverse_powers; [lia|exact Hmod]. }
  assert (Hrel : rel_prime p P).
  { apply prime_rel_prime; [exact Hp|].
    subst P residues.
    apply prime_product_not_divisible__inverse_powers; [exact Hp|].
    apply Forall_forall.
    intros x Hx.
    apply in_lucas_residues__inverse_powers in Hx; lia. }
  assert (Hdiv' : (p | a ^ (p - 1) - 1)).
  { replace ((a ^ (p - 1) - 1) * P)
      with (P * (a ^ (p - 1) - 1)) in Hdiv by ring.
    exact (Gauss p P (a ^ (p - 1) - 1) Hdiv Hrel). }
  apply divide_sub_mod_eq_one__inverse_powers; [lia|exact Hdiv'].
Qed.
Lemma bird_fermat_general__inverse_powers : forall q p,
  prime q -> 1 <= p < q -> (p ^ (q-1)) mod q = 1.
Proof.
intros q p Hq Hp.
  rewrite (fermat_little_prime__inverse_powers q p Hq ltac:(lia)).
  apply Z.mod_small; pose proof (prime_ge_2 _ Hq); lia.
Qed.
Lemma bird_fermat_inverse__inverse_powers : forall p,
  1 <= p <= 1000000006 ->
  ((p^1000000005 mod 1000000007)*p) mod 1000000007 = 1.
Proof.
intros p Hp.
  pose proof (bird_fermat_general__inverse_powers 1000000007 p
    bird_mod_prime__inverse_powers ltac:(lia)) as H.
  refine (eq_trans
    (Z.mul_mod_idemp_l (p^1000000005) p 1000000007 ltac:(discriminate)) _).
  refine (eq_trans
    (f_equal (fun x => x mod 1000000007) (Z.mul_comm (p^1000000005) p)) _).
  refine (eq_trans
    (eq_sym (f_equal (fun x => x mod 1000000007)
      (Z.pow_succ_r p 1000000005 ltac:(vm_compute; discriminate)))) _).
  exact H.
Qed.
Lemma bird_power_range__inverse_powers : forall p k,
  0 <= BirdPower p k < 1000000007.
Proof.
intros; unfold BirdPower; apply Z.mod_pos_bound; lia. Qed.
Lemma bird_power_successors__inverse_powers : forall p k,
  0 <= k ->
  BirdPower p (k+1) = (BirdPower p k*p) mod 1000000007 /\
  BirdPower p (-(k+1)) =
    (BirdPower p (-k)*(p^1000000005 mod 1000000007)) mod 1000000007.
Proof.
intros p k Hk; unfold BirdPower.
  remember (p^1000000005 mod 1000000007) as inv eqn:Einv.
  clear Einv.
  assert (E0 : (0 <=? k) = true) by (apply Z.leb_le; lia).
  assert (E1 : (0 <=? k+1) = true) by (apply Z.leb_le; lia).
  rewrite E0, E1.
  assert (E2 : (0 <=? -(k+1)) = false) by (apply Z.leb_gt; lia).
  rewrite E2.
  split.
  - rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r.
    rewrite Z.mul_mod_idemp_l by lia. reflexivity.
  - destruct (Z.eq_dec k 0) as [->|Hnz].
    + change (inv^1 mod 1000000007 =
        ((p^0 mod 1000000007)*inv) mod 1000000007).
      rewrite Z.pow_1_r, Z.pow_0_r.
      rewrite (Z.mod_small 1 1000000007) by lia.
      rewrite Z.mul_1_l. reflexivity.
    + assert (E3 : (0 <=? -k) = false) by (apply Z.leb_gt; lia).
      rewrite E3.
      replace (- - k) with k by ring.
      replace (- -(k+1)) with (k+1) by ring.
      rewrite Z.pow_add_r by lia; rewrite Z.pow_1_r.
      rewrite Z.mul_mod_idemp_l by lia. reflexivity.
Qed.
Lemma bird_choice_empty__inverse_powers : forall p,
  BirdChoiceWeight p 1 1 = 0.
Proof.
intros; unfold BirdChoiceWeight; apply sum_Z_range_empty; lia. Qed.
Lemma bird_choice_prefix_step__inverse_powers : forall p k,
  0 <= k ->
  BirdChoiceWeight p 1 (k+2) mod 1000000007 =
  (BirdChoiceWeight p 1 (k+1) mod 1000000007 + BirdPower p (k+1)) mod 1000000007.
Proof.
intros p k Hk; unfold BirdChoiceWeight.
  replace (k+2) with ((k+1)+1) by ring.
  rewrite sum_Z_range_extend_right by lia.
  rewrite Z.add_mod_idemp_l by lia. reflexivity.
Qed.
Lemma bird_left_choices_step__inverse_powers : forall p m,
  1 <= m -> BirdLeftChoices p m =
    (BirdLeftChoices p (m-1)+BirdPower p (-(m-1))) mod 1000000007.
Proof.
intros p m Hm; unfold BirdLeftChoices.
  pose proof (sum_Z_range_extend_right 0 (m-1)
    (fun x => BirdPower p (-x)) ltac:(lia)) as E.
  replace (m-1+1) with m in E by ring.
  rewrite E.
  rewrite Z.add_mod_idemp_l by lia. reflexivity.
Qed.
Lemma bird_powers_step__inverse_powers : forall p i inverse ps ips sums,
  1 <= p -> 1 <= i ->
  i < Zlength ps -> i < Zlength ips -> i < Zlength sums ->
  ModularPower p 1000000005 1000000007 inverse ->
  BirdPowers p i ps ips sums ->
  BirdPowers p (i+1)
    (replace_Znth i (Z.rem (Znth (i-1) ps 0*p) 1000000007) ps)
    (replace_Znth i (Z.rem (Znth (i-1) ips 0*inverse) 1000000007) ips)
    (replace_Znth i (Z.rem (Znth (i-1) sums 0+
      Znth i (replace_Znth i (Z.rem (Znth (i-1) ps 0*p) 1000000007) ps) 0) 1000000007) sums).
Proof.
intros p i inverse ps ips sums Hp Hi Hps Hips Hs Hinv Hpow.
  unfold BirdPowers in *; intros k Hk.
  destruct (Z.eq_dec k i) as [->|Hne].
  - repeat rewrite Znth_replace_Znth_Same by lia.
    specialize (Hpow (i-1) ltac:(lia)).
    destruct Hpow as [Ep [Ei [Es [Rp [Ri Rs]]]]].
    unfold ModularPower in Hinv; subst inverse.
    rewrite Ep, Ei, Es.
    pose proof (bird_power_successors__inverse_powers p (i-1) ltac:(lia)) as [Epos Eneg].
    pose proof (bird_power_range__inverse_powers p (i-1)) as Rpos.
    pose proof (bird_power_range__inverse_powers p (-(i-1))) as Rneg.
    pose proof (Z.mod_pos_bound (p^1000000005) 1000000007 ltac:(reflexivity)) as Rinv.
    pose proof (Z.mod_pos_bound (BirdChoiceWeight p 1 (i-1+1)) 1000000007 ltac:(reflexivity)) as Rsum.
    remember (p^1000000005 mod 1000000007) as inv eqn:Einv in *.
    clear Einv.
    rewrite (Z.rem_mod_nonneg (BirdPower p (i-1)*p) 1000000007) by nia.
    rewrite (Z.rem_mod_nonneg
      (BirdPower p (-(i-1))*inv) 1000000007) by nia.
    rewrite Z.rem_mod_nonneg by
      (pose proof (Z.mod_pos_bound (BirdPower p (i-1)*p) 1000000007 ltac:(reflexivity)); lia).

    replace (i-1+1) with i in * by ring.
    rewrite <- Epos, <- Eneg.
    pose proof (bird_choice_prefix_step__inverse_powers p (i-1) ltac:(lia)) as Ec.
    replace (i-1+1) with i in Ec by ring.
    replace (i-1+2) with (i+1) in Ec by ring.
    rewrite <- Ec.
    pose proof (bird_power_range__inverse_powers p i) as Rpi.
    pose proof (bird_power_range__inverse_powers p (-i)) as Rni.
    pose proof (Z.mod_pos_bound (BirdChoiceWeight p 1 (i+1)) 1000000007 ltac:(reflexivity)) as Rsi.
    repeat split; try reflexivity; lia.
  - repeat rewrite Znth_replace_Znth_Diff by lia.
    apply Hpow; lia.
Qed.
Lemma bird_partial_empty__complete_pivots : forall p m,
  BirdPivotPartial p m 1 = 0 /\ BirdWeightedPartial p m 1 = 0.
Proof.
  intros p m. unfold BirdPivotPartial, BirdWeightedPartial.
  rewrite !sum_Z_range_empty by lia. vm_compute. auto.
Qed.
Lemma bird_pivot_partial_steps__complete_pivots : forall p m k,
  1 <= k <= m ->
  BirdPivotPartial p m (k+1) =
    (BirdPivotPartial p m k + BirdPivotWeight p m k) mod 1000000007 /\
  BirdWeightedPartial p m (k+1) =
    (BirdWeightedPartial p m k +
      BirdPivotWeight p m k * BirdChoiceWeight p k (m+1)) mod 1000000007.
Proof.
  intros p m k Hk. unfold BirdPivotPartial, BirdWeightedPartial.
  rewrite !sum_Z_range_extend_right by lia.
  split; rewrite Z.add_mod_idemp_l by lia; reflexivity.
Qed.
Lemma bird_choice_interval_difference__complete_pivots : forall p m k,
  1 <= k <= m ->
  BirdChoiceWeight p k (m+1) mod 1000000007 =
  (BirdChoiceWeight p 1 (m+1) mod 1000000007 -
   BirdChoiceWeight p 1 k mod 1000000007 + 1000000007) mod 1000000007.
Proof.
  intros p m k Hk. unfold BirdChoiceWeight.
  rewrite (sum_Z_range_split 1 k (m+1)) by lia.
  rewrite Z.add_mod by lia.
  rewrite Zminus_mod_idemp_l by lia.
  rewrite Zminus_mod_idemp_r by lia.
  rewrite Z.add_mod_idemp_l by lia.
  replace ((Sum.sum (fun x : Z => 1 <= x < k) (fun x : Z => BirdPower p x) +
    Sum.sum (fun x : Z => k <= x < m+1) (fun x : Z => BirdPower p x)) -
    Sum.sum (fun x : Z => 1 <= x < k) (fun x : Z => BirdPower p x) +
    1000000007)
    with (Sum.sum (fun x : Z => k <= x < m+1)
       (fun x : Z => BirdPower p x) + 1000000007) by ring.
  rewrite Z.add_mod by lia.
  rewrite Z.mod_same, Z.add_0_r, Z.mod_mod by lia. f_equal. ring.
Qed.
Lemma bird_complete_domains_finite__complete_pivots : forall m,
  exists streets : list (list Z),
    NoDup streets /\
    (forall b, In b streets <->
      Zlength b = m /\ Forall (fun x => 1 <= x < m+1) b).
Proof.
  intro m.
  exists (@enum (list Z)
    (fun b => Zlength b = m /\ Forall (fun x => 1 <= x < m+1) b) _).
  split.
  - apply enum_nodup.
  - intro b. exact (iff_sym (@enum_ok (list Z)
      (fun b => Zlength b = m /\ Forall (fun x => 1 <= x < m+1) b) _ b)).
Qed.
Lemma bird_left_neighbour__complete_pivots : forall m alive i,
  1 <= i <= m -> Forall (fun x => 1 <= x <= m) alive ->
  exists l, (l = 0 \/ In l alive) /\ 0 <= l < i /\
    (forall j, In j alive -> j < i -> j <= l).
Proof.
  intros m alive. induction alive as [|x xs IH]; intros i Hi Hb.
  - exists 0. split; [left; reflexivity|]. split; [lia|].
    intros j Hj. inversion Hj.
  - inversion Hb as [|? ? Hx Hxs]; subst.
    destruct (IH i Hi Hxs) as [l [Hl [Hli Hmax]]].
    destruct (Z_lt_dec x i) as [Hxi|Hxi].
    + destruct (Z_le_dec x l) as [Hxl|Hxl].
      * exists l. split.
        -- destruct Hl as [->|Hl]; [left; reflexivity|right; right; exact Hl].
        -- split; [exact Hli|]. intros j [->|Hj] Hji; [lia|apply Hmax; assumption].
      * exists x. split; [right; left; reflexivity|].
        split; [lia|]. intros j [->|Hj] Hji; [lia|].
        specialize (Hmax j Hj Hji). lia.
    + exists l. split.
      * destruct Hl as [->|Hl]; [left; reflexivity|right; right; exact Hl].
      * split; [exact Hli|]. intros j [->|Hj] Hji; [lia|apply Hmax; assumption].
Qed.
Lemma bird_right_neighbour__complete_pivots : forall m alive i,
  1 <= i <= m -> Forall (fun x => 1 <= x <= m) alive ->
  exists r, (r = m+1 \/ In r alive) /\ i < r <= m+1 /\
    (forall j, In j alive -> i < j -> r <= j).
Proof.
  intros m alive. induction alive as [|x xs IH]; intros i Hi Hb.
  - exists (m+1). split; [left; reflexivity|]. split; [lia|].
    intros j Hj. inversion Hj.
  - inversion Hb as [|? ? Hx Hxs]; subst.
    destruct (IH i Hi Hxs) as [r [Hr [Hir Hmin]]].
    destruct (Z_lt_dec i x) as [Hix|Hix].
    + destruct (Z_le_dec r x) as [Hrx|Hrx].
      * exists r. split.
        -- destruct Hr as [->|Hr]; [left; reflexivity|right; right; exact Hr].
        -- split; [exact Hir|]. intros j [->|Hj] Hij; [lia|apply Hmin; assumption].
      * exists x. split; [right; left; reflexivity|].
        split; [lia|]. intros j [->|Hj] Hij; [lia|].
        specialize (Hmin j Hj Hij). lia.
    + exists r. split.
      * destruct Hr as [->|Hr]; [left; reflexivity|right; right; exact Hr].
      * split; [exact Hir|]. intros j [->|Hj] Hij; [lia|apply Hmin; assumption].
Qed.
Lemma bird_erasable_subset__complete_pivots : forall m b alive next i,
  Forall (fun x => 1 <= x <= m) alive ->
  incl next alive -> In i next -> BirdErasable m b alive i ->
  BirdErasable m b next i.
Proof.
  intros m b alive next i Hb Hsub Hin [Hi [l [r [Hl [Hr [Hlr [Hnear Hmem]]]]]]].
  assert (Hbound : forall j, In j alive -> 1 <= j <= m).
  { intros j Hj. apply Forall_forall with (x:=j) in Hb; assumption. }
  assert (Hbn : Forall (fun x => 1 <= x <= m) next).
  { apply Forall_forall. intros j Hj. apply Hbound. apply Hsub. exact Hj. }
  destruct (bird_left_neighbour__complete_pivots m next i (Hbound i Hi) Hbn)
    as [ln [Hln [Hlni Hmax]]].
  destruct (bird_right_neighbour__complete_pivots m next i (Hbound i Hi) Hbn)
    as [rn [Hrn [Hirn Hmin]]].
  assert (Hlow : ln <= l).
  { destruct Hln as [->|Hln].
    - destruct Hl as [->|Hl]; [lia|specialize (Hbound l Hl); lia].
    - destruct (Z_le_dec ln l); [assumption|].
      pose proof (Hnear ln (Hsub ln Hln) ltac:(lia)). lia. }
  assert (Hhigh : r <= rn).
  { destruct Hrn as [->|Hrn].
    - destruct Hr as [->|Hr]; [lia|specialize (Hbound r Hr); lia].
    - destruct (Z_le_dec r rn); [assumption|].
      pose proof (Hnear rn (Hsub rn Hrn) ltac:(lia)). lia. }
  split; [exact Hin|]. exists ln, rn.
  split; [exact Hln|]. split; [exact Hrn|]. split; [lia|]. split.
  - intros j Hj Hji.
    destruct (Z_lt_dec j i); [specialize (Hmax j Hj ltac:(lia)); lia|].
    destruct (Z_lt_dec i j); [specialize (Hmin j Hj ltac:(lia)); lia|lia].
  - lia.
Qed.
Lemma bird_erasable_remove_other__complete_pivots : forall m b alive i j,
  Forall (fun x => 1 <= x <= m) alive -> i <> j ->
  BirdErasable m b alive i ->
  BirdErasable m b (remove Z.eq_dec j alive) i.
Proof.
  intros m b alive i j Hb Hij He.
  apply (bird_erasable_subset__complete_pivots m b alive).
  - exact Hb.
  - intros x Hx. apply in_remove in Hx. tauto.
  - apply in_in_remove; [exact Hij|exact (proj1 He)].
  - exact He.
Qed.
Lemma bird_remove_commute__complete_pivots : forall (alive : list Z) i j,
  remove Z.eq_dec i (remove Z.eq_dec j alive) =
  remove Z.eq_dec j (remove Z.eq_dec i alive).
Proof.
  induction alive as [|x xs IH]; intros i j; simpl; [reflexivity|].
  destruct (Z.eq_dec j x) as [Hjx|Hjx];
    destruct (Z.eq_dec i x) as [Hix|Hix]; simpl;
    repeat match goal with
      | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); simpl; try congruence
      end;
    rewrite IH; reflexivity.
Qed.
Lemma bird_remove_idem__complete_pivots : forall (alive : list Z) i,
  remove Z.eq_dec i (remove Z.eq_dec i alive) = remove Z.eq_dec i alive.
Proof.
  induction alive as [|x xs IH]; intros i; simpl; [reflexivity|].
  destruct (Z.eq_dec i x) as [Hix|Hix]; simpl; [apply IH|].
  destruct (Z.eq_dec i x); [contradiction|]. rewrite IH. reflexivity.
Qed.
Lemma bird_remove_bounds__complete_pivots : forall m alive i,
  Forall (fun x => 1 <= x <= m) alive ->
  Forall (fun x => 1 <= x <= m) (remove Z.eq_dec i alive).
Proof.
  intros m alive i Hb. apply Forall_forall. intros j Hj.
  apply in_remove in Hj as [Hj _].
  apply Forall_forall with (x:=j) in Hb; assumption.
Qed.
Lemma bird_remove_length_lt__complete_pivots : forall (alive : list Z) i,
  In i alive -> (List.length (remove Z.eq_dec i alive) < List.length alive)%nat.
Proof.
  induction alive as [|x xs IH]; intros i Hi; simpl in *; [contradiction|].
  destruct (Z.eq_dec i x) as [Hix|Hix].
  - assert (Hle : (List.length (remove Z.eq_dec i xs) <= List.length xs)%nat).
    { clear IH Hi. induction xs as [|y ys IHys]; simpl; [lia|].
      destruct (Z.eq_dec i y); simpl; lia. }
    lia.
  - destruct Hi as [Hi|Hi]; [congruence|]. specialize (IH i Hi). simpl. lia.
Qed.
Lemma bird_erase_bounds__complete_pivots : forall m b alive next,
  BirdErase m b alive next -> Forall (fun x => 1 <= x <= m) alive ->
  Forall (fun x => 1 <= x <= m) next.
Proof.
  intros m b alive next [i [_ ->]] Hb.
  apply bird_remove_bounds__complete_pivots. exact Hb.
Qed.
Lemma bird_erase_closure_bounds__complete_pivots : forall m b alive next,
  clos_refl_trans (list Z) (BirdErase m b) alive next ->
  Forall (fun x => 1 <= x <= m) alive ->
  Forall (fun x => 1 <= x <= m) next.
Proof.
  intros m b alive next Hpath. induction Hpath; intro Hb.
  - eapply bird_erase_bounds__complete_pivots; eassumption.
  - exact Hb.
  - apply IHHpath2. apply IHHpath1. exact Hb.
Qed.
Lemma bird_erase_remove_simulation__complete_pivots : forall m b alive next i,
  clos_refl_trans (list Z) (BirdErase m b) alive next ->
  Forall (fun x => 1 <= x <= m) alive ->
  clos_refl_trans (list Z) (BirdErase m b)
    (remove Z.eq_dec i alive) (remove Z.eq_dec i next).
Proof.
  intros m b alive next i Hpath. induction Hpath; intro Hb.
  - destruct H as [j [Hej ->]].
    destruct (Z.eq_dec i j) as [->|Hij].
    + rewrite bird_remove_idem__complete_pivots. apply rt_refl.
    + rewrite bird_remove_commute__complete_pivots.
      apply rt_step. exists j. split; [|reflexivity].
      apply bird_erasable_remove_other__complete_pivots; [exact Hb|congruence|exact Hej].
  - apply rt_refl.
  - eapply rt_trans.
    + apply IHHpath1. exact Hb.
    + apply IHHpath2. eapply bird_erase_closure_bounds__complete_pivots; eassumption.
Qed.
Lemma bird_closure_first__complete_pivots : forall (A : Type) (R : A -> A -> Prop) x z,
  clos_refl_trans A R x z -> x <> z ->
  exists y, R x y /\ clos_refl_trans A R y z.
Proof.
  intros A R x z Hp. induction Hp; intro Hneq.
  - exists y. split; [exact H|apply rt_refl].
  - contradiction.
  - destruct (prop_dec (x = y)) as [Heq|Heq].
    + subst y. apply IHHp2. exact Hneq.
    + destruct (IHHp1 Heq) as [u [Hxu Huy]].
      exists u. split; [exact Hxu|]. eapply rt_trans; eassumption.
Qed.
Lemma bird_least_member__complete_pivots : forall (alive : list Z) (P : Z -> Prop),
  (exists i, In i alive /\ P i) ->
  exists i, In i alive /\ P i /\ (forall j, In j alive -> P j -> i <= j).
Proof.
  induction alive as [|x xs IH]; intros P Hex.
  - destruct Hex as [i [Hi _]]. inversion Hi.
  - destruct (prop_dec (exists i, In i xs /\ P i)) as [Htail|Htail].
    + destruct (IH P Htail) as [i [Hi [HPi Hmin]]].
      destruct (prop_dec (P x)) as [HPx|HPx].
      * destruct (Z_le_dec x i) as [Hxi|Hxi].
        -- exists x. split; [left; reflexivity|]. split; [exact HPx|].
           intros j [->|Hj] HPj; [lia|]. specialize (Hmin j Hj HPj). lia.
        -- exists i. split; [right; exact Hi|]. split; [exact HPi|].
           intros j [->|Hj] HPj; [lia|apply Hmin; assumption].
      * exists i. split; [right; exact Hi|]. split; [exact HPi|].
        intros j [->|Hj] HPj; [contradiction|apply Hmin; assumption].
    + destruct Hex as [i [[Hi|Hi] HPi]].
      * subst i. exists x. split; [left; reflexivity|]. split; [exact HPi|].
        intros j [->|Hj] HPj; [lia|].
        exfalso. apply Htail. exists j. auto.
      * exfalso. apply Htail. exists i. auto.
Qed.
Lemma bird_left_erase_completion__complete_pivots : forall m b alive,
  Forall (fun x => 1 <= x <= m) alive ->
  clos_refl_trans (list Z) (BirdErase m b) alive (@nil Z) ->
  clos_refl_trans (list Z) (BirdLeftErase m b) alive (@nil Z).
Proof.
  intros m b.
  assert (Hmain : forall size alive, List.length alive = size ->
    Forall (fun x => 1 <= x <= m) alive ->
    clos_refl_trans (list Z) (BirdErase m b) alive (@nil Z) ->
    clos_refl_trans (list Z) (BirdLeftErase m b) alive (@nil Z)).
  { intro size. induction size using lt_wf_ind.
    intros alive Hsize Hb Hcomplete.
    destruct alive as [|x xs].
    - apply rt_refl.
    - destruct (bird_closure_first__complete_pivots (list Z) (BirdErase m b)
        (x::xs) (@nil Z) Hcomplete ltac:(discriminate)) as [next [[j [Hej Hnext]] Hrest]].
      assert (Hex : exists j, In j (x::xs) /\ BirdErasable m b (x::xs) j).
      { exists j. split; [exact (proj1 Hej)|exact Hej]. }
      destruct (bird_least_member__complete_pivots (x::xs)
        (BirdErasable m b (x::xs)) Hex) as [i [Hi [Hei Hleast]]].
      eapply rt_trans with (y:=remove Z.eq_dec i (x::xs)).
      + apply rt_step. exists i. split; [exact Hei|]. split.
        * intros k Hk. apply Hleast; [exact (proj1 Hk)|exact Hk].
        * reflexivity.
      + eapply H with (m:=List.length (remove Z.eq_dec i (x::xs))).
        * rewrite <- Hsize. apply bird_remove_length_lt__complete_pivots. exact Hi.
        * reflexivity.
        * apply bird_remove_bounds__complete_pivots. exact Hb.
        * pose proof (bird_erase_remove_simulation__complete_pivots m b
            (x::xs) (@nil Z) i Hcomplete Hb) as Hsim.
          simpl in Hsim. exact Hsim. }
  intros alive Hb Hcomplete.
  apply (Hmain (List.length alive) alive eq_refl Hb Hcomplete).
Qed.
Lemma bird_left_erase_deterministic__complete_pivots : forall m b alive x y,
  BirdLeftErase m b alive x -> BirdLeftErase m b alive y -> x = y.
Proof.
  intros m b alive x y [i [Hi [Hleasti ->]]] [j [Hj [Hleastj ->]]].
  assert (i=j) by (specialize (Hleasti j Hj); specialize (Hleastj i Hi); lia).
  subst j. reflexivity.
Qed.
Lemma bird_left_erase_forget__complete_pivots : forall m b alive next,
  BirdLeftErase m b alive next -> BirdErase m b alive next.
Proof.
  intros m b alive next [i [Hi [_ ->]]]. exists i. auto.
Qed.
Lemma bird_left_closure_forget__complete_pivots : forall m b alive next,
  clos_refl_trans (list Z) (BirdLeftErase m b) alive next ->
  clos_refl_trans (list Z) (BirdErase m b) alive next.
Proof.
  intros m b alive next Hp. induction Hp.
  - apply rt_step. apply bird_left_erase_forget__complete_pivots. exact H.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.
Lemma bird_closure_last__complete_pivots : forall (A : Type) (R : A -> A -> Prop) x z,
  clos_refl_trans A R x z -> x <> z ->
  exists y, clos_refl_trans A R x y /\ R y z.
Proof.
  intros A R x z Hp. induction Hp; intro Hneq.
  - exists x. split; [apply rt_refl|exact H].
  - contradiction.
  - destruct (prop_dec (y = z)) as [Heq|Heq].
    + subst y. apply IHHp1. exact Hneq.
    + destruct (IHHp2 Heq) as [u [Hyu Huz]].
      exists u. split; [eapply rt_trans; eassumption|exact Huz].
Qed.
Lemma bird_remove_nodup__complete_pivots : forall (alive : list Z) i,
  NoDup alive -> NoDup (remove Z.eq_dec i alive).
Proof.
  induction alive as [|x xs IH]; intros i Hnd; simpl; [constructor|].
  inversion Hnd as [|? ? Hnot Hxs]; subst.
  destruct (Z.eq_dec i x); [apply IH; exact Hxs|].
  constructor; [|apply IH; exact Hxs].
  intro Hin. apply in_remove in Hin as [Hin _]. contradiction.
Qed.
Lemma bird_erase_closure_nodup__complete_pivots : forall m b alive next,
  clos_refl_trans (list Z) (BirdErase m b) alive next ->
  NoDup alive -> NoDup next.
Proof.
  intros m b alive next Hp. induction Hp; intro Hnd.
  - destruct H as [i [_ ->]]. apply bird_remove_nodup__complete_pivots. exact Hnd.
  - exact Hnd.
  - apply IHHp2. apply IHHp1. exact Hnd.
Qed.
Lemma bird_remove_nil_singleton__complete_pivots : forall (alive : list Z) i,
  NoDup alive -> In i alive -> remove Z.eq_dec i alive = (@nil Z) -> alive = [i].
Proof.
  intros alive i Hnd Hi Hr. destruct alive as [|x xs]; [contradiction|].
  inversion Hnd as [|? ? Hnot Hxs]; subst.
  simpl in Hr. destruct (Z.eq_dec i x) as [Hix|Hix]; [|discriminate].
  subst x. f_equal. destruct xs as [|y ys]; [reflexivity|].
  simpl in Hr. destruct (Z.eq_dec i y) as [Hiy|Hiy]; [|discriminate].
  exfalso. apply Hnot. subst y. left. reflexivity.
Qed.
Lemma bird_complete_has_pivot__complete_pivots : forall m b,
  1 <= m ->
  clos_refl_trans (list Z) (BirdErase m b) (Zrange 1 (m+1)) (@nil Z) ->
  exists pivot, BirdLastPivot m b pivot.
Proof.
  intros m b Hm Hcomplete.
  assert (Hb : Forall (fun x => 1 <= x <= m) (Zrange 1 (m+1))).
  { apply Forall_forall. intros j Hj. apply In_Zrange in Hj. lia. }
  pose proof (bird_left_erase_completion__complete_pivots m b
    (Zrange 1 (m+1)) Hb Hcomplete) as Hleft.
  assert (Hne : Zrange 1 (m+1) <> (@nil Z)).
  { intro Heq. assert (Hin : In 1 (Zrange 1 (m+1))).
    { apply In_Zrange. lia. } rewrite Heq in Hin. contradiction. }
  destruct (bird_closure_last__complete_pivots (list Z) (BirdLeftErase m b)
    (Zrange 1 (m+1)) (@nil Z) Hleft Hne) as [last [Hprefix Hfinal]].
  destruct Hfinal as [i [Hei [Hleast Hremove]]].
  assert (Hlast_nd : NoDup last).
  { eapply bird_erase_closure_nodup__complete_pivots.
    - apply bird_left_closure_forget__complete_pivots. exact Hprefix.
    - apply NoDup_Zrange. }
  assert (Heqlast : last = [i]).
  { apply (bird_remove_nil_singleton__complete_pivots last i Hlast_nd (proj1 Hei)).
    symmetry. exact Hremove. }
  exists i. split.
  - pose proof (bird_erase_closure_bounds__complete_pivots m b
      (Zrange 1 (m+1)) last
      (bird_left_closure_forget__complete_pivots m b _ _ Hprefix) Hb) as Hbl.
    apply Forall_forall with (x:=i) in Hbl; [exact Hbl|exact (proj1 Hei)].
  - subst last. split; [exact Hprefix|exact Hei].
Qed.
Lemma bird_deterministic_paths_comparable__complete_pivots :
  forall (A : Type) (R : A -> A -> Prop),
  (forall x y z, R x y -> R x z -> y = z) ->
  forall x y z, clos_refl_trans A R x y -> clos_refl_trans A R x z ->
  clos_refl_trans A R y z \/ clos_refl_trans A R z y.
Proof.
  intros A R Hdet x y z Hxy Hxz.
  apply clos_rt_rt1n in Hxy. apply clos_rt_rt1n in Hxz.
  revert z Hxz. induction Hxy as [x|x u y Hxu Huy IH]; intros z Hxz.
  - left. apply clos_rt1n_rt. exact Hxz.
  - inversion Hxz; subst.
    + right. eapply rt_trans; [apply rt_step; exact Hxu|].
      apply clos_rt1n_rt. exact Huy.
    + match goal with
      | Hstep : R x ?mid, Hpath : clos_refl_trans_1n A R ?mid z |- _ =>
          assert (Hmiddle : mid = u) by (eapply Hdet; eassumption);
          rewrite Hmiddle in Hpath;
          exact (IH z Hpath)
      end.
Qed.
Lemma bird_left_closure_length_le__complete_pivots : forall m b alive next,
  clos_refl_trans (list Z) (BirdLeftErase m b) alive next ->
  (List.length next <= List.length alive)%nat.
Proof.
  intros m b alive next Hp. induction Hp.
  - destruct H as [i [Hi [_ ->]]].
    pose proof (bird_remove_length_lt__complete_pivots x i (proj1 Hi)). lia.
  - lia.
  - lia.
Qed.
Lemma bird_left_closure_equal_length__complete_pivots : forall m b alive next,
  clos_refl_trans (list Z) (BirdLeftErase m b) alive next ->
  List.length alive = List.length next -> alive = next.
Proof.
  intros m b alive next Hp. induction Hp; intro Hlen.
  - destruct H as [i [Hi [_ ->]]].
    pose proof (bird_remove_length_lt__complete_pivots x i (proj1 Hi)). lia.
  - reflexivity.
  - pose proof (bird_left_closure_length_le__complete_pivots m b x y Hp1).
    pose proof (bird_left_closure_length_le__complete_pivots m b y z Hp2).
    transitivity y; [apply IHHp1|apply IHHp2]; lia.
Qed.
Lemma bird_last_pivot_unique__complete_pivots : forall m b p q,
  BirdLastPivot m b p -> BirdLastPivot m b q -> p = q.
Proof.
  intros m b p q [_ [Hp _]] [_ [Hq _]].
  destruct (bird_deterministic_paths_comparable__complete_pivots
    (list Z) (BirdLeftErase m b)
    (bird_left_erase_deterministic__complete_pivots m b)
    (Zrange 1 (m+1)) [p] [q] Hp Hq) as [Hpq|Hqp].
  - assert ([p]=[q]) by
      (eapply bird_left_closure_equal_length__complete_pivots; [exact Hpq|reflexivity]).
    congruence.
  - assert ([q]=[p]) by
      (eapply bird_left_closure_equal_length__complete_pivots; [exact Hqp|reflexivity]).
    congruence.
Qed.
Lemma bird_last_pivot_complete__complete_pivots : forall m b pivot,
  BirdLastPivot m b pivot ->
  clos_refl_trans (list Z) (BirdErase m b) (Zrange 1 (m+1)) (@nil Z).
Proof.
  intros m b pivot [_ [Hprefix Hei]].
  eapply rt_trans with (y:=[pivot]).
  - apply bird_left_closure_forget__complete_pivots. exact Hprefix.
  - apply rt_step. exists pivot. split; [exact Hei|].
    simpl. destruct (Z.eq_dec pivot pivot); [reflexivity|contradiction].
Qed.
Lemma bird_last_pivot_partition__complete_pivots : forall m b,
  1 <= m ->
  (clos_refl_trans (list Z) (BirdErase m b) (Zrange 1 (m+1)) (@nil Z) <->
   exists! pivot, BirdLastPivot m b pivot).
Proof.
  intros m b Hm. split.
  - intro Hcomplete.
    destruct (bird_complete_has_pivot__complete_pivots m b Hm Hcomplete) as [p Hp].
    exists p. split; [exact Hp|]. intros q Hq.
    eapply bird_last_pivot_unique__complete_pivots; eassumption.
  - intros [p [Hp _]]. apply (bird_last_pivot_complete__complete_pivots m b p Hp).
Qed.
Lemma bird_fold_add__complete_pivots : forall (A : Type) (xs : list A) (f g : A -> Z),
  fold_right (fun x acc => f x + g x + acc) 0 xs =
  fold_right (fun x acc => f x + acc) 0 xs +
  fold_right (fun x acc => g x + acc) 0 xs.
Proof.
  intros A xs f g. induction xs as [|x xs IH]; simpl; [ring|rewrite IH; ring].
Qed.
Lemma bird_fold_ext__complete_pivots : forall (A : Type) (xs : list A) (f g : A -> Z),
  (forall x, In x xs -> f x = g x) ->
  fold_right (fun x acc => f x + acc) 0 xs =
  fold_right (fun x acc => g x + acc) 0 xs.
Proof.
  intros A xs f g. induction xs as [|x xs IH]; intro Hfg; simpl; [reflexivity|].
  rewrite (Hfg x (or_introl eq_refl)). rewrite IH; [reflexivity|].
  intros y Hy. apply Hfg. right. exact Hy.
Qed.
Lemma bird_fold_zero__complete_pivots : forall (A : Type) (xs : list A) (f : A -> Z),
  (forall x, In x xs -> f x = 0) ->
  fold_right (fun x acc => f x + acc) 0 xs = 0.
Proof.
  intros A xs f Hz.
  rewrite (bird_fold_ext__complete_pivots A xs f (fun _=>0) Hz).
  clear Hz f. induction xs; simpl; [reflexivity|exact IHxs].
Qed.
Lemma bird_fold_permutation__complete_pivots : forall (A : Type) (xs ys : list A) (f : A -> Z),
  Permutation xs ys ->
  fold_right (fun x acc => f x + acc) 0 xs =
  fold_right (fun x acc => f x + acc) 0 ys.
Proof.
  intros A xs ys f Hp. induction Hp; simpl; [reflexivity|congruence|ring|congruence].
Qed.
Lemma bird_sum_enum__complete_pivots : forall (A : Type) (P : A -> Prop)
  (HP : Finite P) (f : A -> Z) (xs : list A),
  NoDup xs -> (forall x, P x <-> In x xs) ->
  @Sum.sum A P HP f = fold_right (fun x acc => f x + acc) 0 xs.
Proof.
  intros A P HP f xs Hnd Hxs. unfold Sum.sum.
  apply bird_fold_permutation__complete_pivots.
  apply NoDup_Permutation; [apply enum_nodup|exact Hnd|].
  intro x. exact (iff_trans (iff_sym (@enum_ok A P HP x)) (Hxs x)).
Qed.
Lemma bird_fold_filter__complete_pivots : forall (A : Type) (xs : list A)
  (P : A -> Prop) (f : A -> Z),
  fold_right (fun x acc => f x + acc) 0
    (filter (fun x => if prop_dec (P x) then true else false) xs) =
  fold_right (fun x acc => (if prop_dec (P x) then f x else 0) + acc) 0 xs.
Proof.
  intros A xs P f. induction xs as [|x xs IH]; simpl; [reflexivity|].
  destruct (prop_dec (P x)); simpl; rewrite IH; lia.
Qed.
Lemma bird_fold_fubini__complete_pivots : forall (A B : Type)
  (xs : list A) (ys : list B) (f : A -> B -> Z),
  fold_right (fun x acc =>
    fold_right (fun y acc' => f x y + acc') 0 ys + acc) 0 xs =
  fold_right (fun y acc =>
    fold_right (fun x acc' => f x y + acc') 0 xs + acc) 0 ys.
Proof.
  intros A B xs ys f. induction xs as [|x xs IH]; simpl.
  - induction ys; simpl; auto.
  - rewrite IH. rewrite <- bird_fold_add__complete_pivots. reflexivity.
Qed.
Lemma bird_fold_unique__complete_pivots : forall (A : Type) (xs : list A)
  (P : A -> Prop) (i : A) (v : Z),
  NoDup xs -> In i xs ->
  (forall x, In x xs -> (P x <-> x = i)) ->
  fold_right (fun x acc => (if prop_dec (P x) then v else 0) + acc) 0 xs = v.
Proof.
  intros A xs P i v Hnd. induction Hnd as [|x xs Hnot Hnd IH]; intros Hi HP.
  - contradiction.
  - simpl. destruct Hi as [Hix|Hi].
    + subst x. destruct (prop_dec (P i)) as [HPi|HPi].
      * rewrite (bird_fold_zero__complete_pivots A xs
          (fun x => if prop_dec (P x) then v else 0)).
        -- lia.
        -- intros x Hx. destruct (prop_dec (P x)) as [HPx|HPx]; [|reflexivity].
           exfalso. apply Hnot. apply (proj1 (HP x (or_intror Hx))) in HPx.
           subst x. exact Hx.
      * exfalso. apply HPi. apply (proj2 (HP i (or_introl eq_refl))). reflexivity.
    + destruct (prop_dec (P x)) as [HPx|HPx].
      * apply (proj1 (HP x (or_introl eq_refl))) in HPx.
        subst x. contradiction.
      * simpl. apply IH; [exact Hi|]. intros y Hy. apply HP. right. exact Hy.
Qed.
Lemma bird_finite_partition_fold__complete_pivots : forall (A B : Type)
  (xs : list A) (ys : list B) (P : A -> Prop) (R : A -> B -> Prop) (f : A -> Z),
  NoDup ys ->
  (forall x, In x xs ->
    (P x <-> exists! y, In y ys /\ R x y)) ->
  (forall x y, In x xs -> In y ys -> R x y -> P x) ->
  fold_right (fun x acc => (if prop_dec (P x) then f x else 0) + acc) 0 xs =
  fold_right (fun y acc =>
    fold_right (fun x acc' => (if prop_dec (R x y) then f x else 0) + acc') 0 xs + acc) 0 ys.
Proof.
  intros A B xs ys P R f Hnd Hpartition Hsound.
  rewrite <- bird_fold_fubini__complete_pivots.
  apply bird_fold_ext__complete_pivots. intros x Hx.
  destruct (prop_dec (P x)) as [HPx|HPx].
  - destruct (proj1 (Hpartition x Hx) HPx) as [i [[Hi HRi] Hunique]].
    symmetry. apply (bird_fold_unique__complete_pivots B ys (R x) i (f x) Hnd Hi).
    intros y Hy. split.
    + intro HRy. symmetry. apply Hunique. auto.
    + intros ->. exact HRi.
  - symmetry. apply bird_fold_zero__complete_pivots. intros y Hy.
    destruct (prop_dec (R x y)) as [HRxy|HRxy]; [|reflexivity].
    exfalso. apply HPx. eapply Hsound; eassumption.
Qed.
Lemma bird_finite_partition_sum__complete_pivots : forall (A B : Type)
  (P : A -> Prop) (Q : B -> Prop) (C : A -> Prop) (R : A -> B -> Prop)
  (HP : Finite P) (HQ : Finite Q) (f : A -> Z),
  (forall x, P x -> (C x <-> exists! y, Q y /\ R x y)) ->
  (forall x y, P x -> Q y -> R x y -> C x) ->
  @Sum.sum A (fun x => P x /\ C x) (@Finite_subset A P C HP) f =
  @Sum.sum B Q HQ
    (fun y => @Sum.sum A (fun x => P x /\ R x y)
      (@Finite_subset A P (fun x => R x y) HP) f).
Proof.
  intros A B P Q C R HP HQ f Hpart Hsound.
  unfold Sum.sum. cbn [Finite_subset enum].
  rewrite bird_fold_filter__complete_pivots.
  transitivity (fold_right (fun y acc =>
    fold_right (fun x acc' => (if prop_dec (R x y) then f x else 0) + acc')
      0 (@enum A P HP) + acc) 0 (@enum B Q HQ)).
  - apply bird_finite_partition_fold__complete_pivots; [apply enum_nodup| |].
    + intros x Hx. apply (proj2 (@enum_ok A P HP x)) in Hx.
      rewrite Hpart by exact Hx. split.
      * intros [y [[HQy HRy] Hu]]. exists y. split.
        -- split; [exact (proj1 (@enum_ok B Q HQ y) HQy)|exact HRy].
        -- intros z [Hz HRz]. apply Hu. split; [exact (proj2 (@enum_ok B Q HQ z) Hz)|exact HRz].
      * intros [y [[Hy HRy] Hu]]. exists y. split.
        -- split; [exact (proj2 (@enum_ok B Q HQ y) Hy)|exact HRy].
        -- intros z [HQz HRz]. apply Hu. split; [exact (proj1 (@enum_ok B Q HQ z) HQz)|exact HRz].
    + intros x y Hx Hy HRxy. apply Hsound with (y:=y).
      * exact (proj2 (@enum_ok A P HP x) Hx).
      * exact (proj2 (@enum_ok B Q HQ y) Hy).
      * exact HRxy.
  - apply bird_fold_ext__complete_pivots. intros y Hy.
    symmetry. apply bird_fold_filter__complete_pivots.
Qed.
Lemma bird_complete_partition_sum__complete_pivots : forall p m,
  1 <= m -> BirdCompleteWeight p m = BirdPivotPartial p m (m+1).
Proof.
  intros p m Hm. unfold BirdCompleteWeight.
  destruct (m =? 0) eqn:Hm0; [apply Z.eqb_eq in Hm0; lia|].
  unfold BirdPivotPartial, BirdPivotWeight.
  f_equal.
  apply (bird_finite_partition_sum__complete_pivots
    (list Z) Z
    (fun b => Zlength b = m /\ Forall (fun x => 1 <= x < m+1) b)
    (fun k => 1 <= k < m+1)
    (fun b => clos_refl_trans (list Z) (BirdErase m b) (Zrange 1 (m+1)) (@nil Z))
    (fun b k => BirdLastPivot m b k)).
  - intros b Hb. rewrite bird_last_pivot_partition__complete_pivots by exact Hm.
    split.
    + intros [k [Hk Hu]]. exists k. split.
      * split; [destruct Hk as [Hbound _]; lia|exact Hk].
      * intros j [_ Hj]. apply Hu. exact Hj.
    + intros [k [[Hbound Hk] Hu]]. exists k. split; [exact Hk|].
      intros j Hj. apply Hu. split; [destruct Hj as [Hboundj _]; lia|exact Hj].
  - intros b k Hb Hk Hpivot.
    apply (bird_last_pivot_complete__complete_pivots m b k Hpivot).
Qed.
Lemma bird_complete_table_advance__complete_pivots : forall p n row stop fs gs,
  1 <= row <= n -> stop = row+1 ->
  BirdCompleteTable p n row stop fs gs ->
  BirdCompleteTable p n (row+1) 1 fs gs.
Proof.
  intros p n row stop fs gs Hrow ->
    [Hf0 [Hg0 [Hprefix [Hactive [Hsuffix Hranges]]]]].
  unfold BirdCompleteTable.
  split; [exact Hf0|]. split; [exact Hg0|]. split.
  - intros m Hm. destruct (Z_lt_dec m row) as [Hlt|Hlt].
    + apply Hprefix. lia.
    + assert (m=row) by lia. subst m.
      destruct (Hactive ltac:(lia)) as [Hf Hg]. split; [|exact Hg].
      rewrite bird_complete_partition_sum__complete_pivots by lia. exact Hf.
  - split.
    + intro Hnext.
      destruct (Hsuffix (row+1) ltac:(lia)) as [Hf Hg].
      destruct (bird_partial_empty__complete_pivots p (row+1)) as [Hfp Hgp].
      split; [rewrite Hfp; exact Hf|rewrite Hgp; exact Hg].
    + split; [|exact Hranges]. intros m Hm. apply Hsuffix. lia.
Qed.
Lemma bird_mod_trial_certificate__complete_pivots : forall d,
  2 <= d <= 31623 -> 1000000007 mod d <> 0.
Proof.
  assert (Hcert : forallb (fun d => negb (Z.eqb (1000000007 mod d) 0))
    (Zrange 2 31624) = true) by (vm_compute; reflexivity).
  intros d Hd.
  apply forallb_forall with (x:=d) in Hcert.
  - apply Bool.negb_true_iff in Hcert. apply Z.eqb_neq in Hcert. exact Hcert.
  - apply In_Zrange. lia.
Qed.
Lemma bird_mod_prime__complete_pivots : prime 1000000007.
Proof.
  apply prime_alt. unfold prime'. split; [lia|].
  intros d Hd [q Hq].
  destruct (Z_le_dec d 31623) as [Hsmall|Hlarge].
  - apply (bird_mod_trial_certificate__complete_pivots d ltac:(lia)).
    apply Zdivide_mod. exists q. exact Hq.
  - assert (Hqbound : 2 <= q <= 31623) by nia.
    apply (bird_mod_trial_certificate__complete_pivots q Hqbound).
    apply Zdivide_mod. exists d. nia.
Qed.
Lemma prime_product_not_divisible__complete_pivots :
  forall p l,
    prime p ->
    Forall (fun x => 1 <= x < p) l ->
    ~ (p | fold_right Z.mul 1 l).
Proof.
  intros p l Hp Hall.
  induction Hall as [|x l Hx Hall IH]; simpl.
  - intros [q Hq].
    pose proof (prime_ge_2 p Hp).
    destruct (Z_le_gt_dec q 0); nia.
  - intros Hdiv.
    apply prime_mult in Hdiv; [|exact Hp].
    destruct Hdiv as [Hxdiv|Hrest].
    + destruct Hxdiv as [q Hq].
      pose proof (prime_ge_2 p Hp).
      destruct (Z_le_gt_dec q 0); nia.
    + exact (IH Hrest).
Qed.
Lemma NoDup_map_Zof_nat_seq__complete_pivots :
  forall start len,
    NoDup (map Z.of_nat (seq start len)).
Proof.
  intros.
  apply NoDup_map_NoDup_ForallPairs.
  - unfold ForallPairs. intros a b _ _ Heq.
    now apply Nat2Z.inj in Heq.
  - apply seq_NoDup.
Qed.
Lemma in_lucas_residues__complete_pivots :
  forall p x,
    1 < p ->
    In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) <->
    1 <= x < p.
Proof.
  intros p x Hp.
  rewrite in_map_iff.
  split.
  - intros [n [Hx Hin]].
    subst x.
    apply in_seq in Hin.
    zify; lia.
  - intros Hx.
    exists (Z.to_nat x).
    split.
    + rewrite Z2Nat.id by lia. reflexivity.
    + apply in_seq. zify; lia.
Qed.
Lemma prime_mul_mod_cancel__complete_pivots :
  forall p a x y,
    prime p -> 0 < a < p -> 1 <= x < p -> 1 <= y < p ->
    (a * x) mod p = (a * y) mod p -> x = y.
Proof.
  intros p a x y Hp Ha Hx Hy Heq.
  pose proof (prime_ge_2 p Hp) as Hp2.
  assert (Hdiv : (p | a * (x - y))).
  { apply Zmod_divide; [lia|].
    replace (a * (x - y)) with (a * x - a * y) by ring.
    rewrite Zminus_mod, Heq, Z.sub_diag.
    apply Z.mod_0_l; lia. }
  assert (Hrel : rel_prime p a).
  { apply rel_prime_sym.
    destruct Hp as [Hpgt Hall].
    apply Hall; lia. }
  pose proof (Gauss p a (x - y) Hdiv Hrel) as Hdivxy.
  destruct Hdivxy as [k Hk].
  assert (-p < x - y < p) by lia.
  subst.
  assert (-1 < k) by (apply (Zmult_lt_reg_r (-1) k p); lia).
  assert (k < 1) by (apply (Zmult_lt_reg_r k 1 p); lia).
  lia.
Qed.
Lemma prime_mul_residue_in_lucas_residues__complete_pivots :
  forall p a x,
    prime p -> 0 < a < p ->
    In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) ->
    In ((a * x) mod p)
      (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
  intros p a x Hp Ha Hx.
  pose proof (prime_ge_2 p Hp) as Hp2.
  apply in_lucas_residues__complete_pivots; [lia|].
  apply in_lucas_residues__complete_pivots in Hx; [|lia].
  split.
  - assert (Hrel_pa : rel_prime p a).
    { apply rel_prime_sym.
      destruct Hp as [Hpgt Hall]. apply Hall; lia. }
    assert (Hrel_px : rel_prime p x).
    { apply rel_prime_sym.
      destruct Hp as [Hpgt Hall]. apply Hall; lia. }
    pose proof (rel_prime_mult p a x Hrel_pa Hrel_px) as Hrel_p_ax.
    pose proof (Zrel_prime_neq_mod_0 (a * x) p ltac:(lia)
      (rel_prime_sym _ _ Hrel_p_ax)) as Hnz.
    pose proof (Z.mod_pos_bound (a * x) p ltac:(lia)) as Hbound.
    lia.
  - apply Z.mod_pos_bound; lia.
Qed.
Lemma prime_mul_residue_preimage__complete_pivots :
  forall p a z,
    prime p -> 0 < a < p ->
    In z (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) ->
    exists x,
      (a * x) mod p = z /\
      In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
  intros p a z Hp Ha Hz.
  pose proof (prime_ge_2 p Hp) as Hp2.
  assert (Hrel_ap : rel_prime a p).
  { destruct Hp as [Hpgt Hall]. apply Hall; lia. }
  pose proof (rel_prime_bezout a p Hrel_ap) as Hbez.
  destruct Hbez as [u v Huv].
  exists ((u * z) mod p).
  assert (Hzrange : 1 <= z < p).
  { apply in_lucas_residues__complete_pivots in Hz; lia. }
  assert (Hmap : (a * ((u * z) mod p)) mod p = z).
  { rewrite (Z.mul_mod_idemp_r a (u * z) p) by lia.
    replace (a * (u * z)) with ((u * a) * z) by ring.
    assert (((u * a) * z) mod p = z mod p).
    { replace (u * a) with (1 - v * p) by lia.
      replace ((1 - v * p) * z) with (z + (-v * z) * p) by ring.
      rewrite Z.mod_add by lia. reflexivity. }
    rewrite H.
    apply Z.mod_small; lia. }
  split; [exact Hmap|].
  apply in_lucas_residues__complete_pivots; [lia|].
  pose proof (Z.mod_pos_bound (u * z) p ltac:(lia)) as Hbound.
  split; [|lia].
  destruct (Z.eq_dec ((u * z) mod p) 0) as [Hzero|Hnz]; [|lia].
  rewrite Hzero in Hmap.
  rewrite Z.mul_0_r in Hmap.
  rewrite Z.mod_0_l in Hmap by lia.
  lia.
Qed.
Lemma lucas_residues_mul_permutation__complete_pivots :
  forall p a,
    prime p -> 0 < a < p ->
    Permutation
      (map (fun x => (a * x) mod p)
        (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))))
      (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
  intros p a Hp Ha.
  pose proof (prime_ge_2 p Hp) as Hp2.
  apply NoDup_Permutation.
  - apply NoDup_map_NoDup_ForallPairs.
    + unfold ForallPairs. intros x y Hx Hy Heq.
      eapply prime_mul_mod_cancel__complete_pivots.
      * exact Hp.
      * exact Ha.
      * apply in_lucas_residues__complete_pivots in Hx; lia.
      * apply in_lucas_residues__complete_pivots in Hy; lia.
      * exact Heq.
    + apply NoDup_map_Zof_nat_seq__complete_pivots.
  - apply NoDup_map_Zof_nat_seq__complete_pivots.
  - intros z.
    rewrite in_map_iff.
    split.
    + intros [x [Hz Hx]].
      subst z.
      now apply prime_mul_residue_in_lucas_residues__complete_pivots.
    + intros Hz.
      destruct
        (prime_mul_residue_preimage__complete_pivots p a z Hp Ha Hz)
        as [x [Hmap Hx]].
      exists x. auto.
Qed.
Lemma fold_right_Zmul_permutation__complete_pivots :
  forall l1 l2,
    Permutation l1 l2 ->
    fold_right Z.mul 1 l1 = fold_right Z.mul 1 l2.
Proof.
  intros l1 l2 Hperm.
  induction Hperm; simpl.
  - reflexivity.
  - now rewrite IHHperm.
  - ring.
  - congruence.
Qed.
Lemma fold_right_Zmul_map_mod__complete_pivots :
  forall p a l,
    p <> 0 ->
    fold_right Z.mul 1 (map (fun x => (a * x) mod p) l) mod p =
    (a ^ Z.of_nat (length l) * fold_right Z.mul 1 l) mod p.
Proof.
  intros p a l Hp.
  induction l as [|x xs IH].
  - change (1 mod p = (a ^ 0 * 1) mod p).
    rewrite Z.pow_0_r. ring_simplify. reflexivity.
  - simpl.
    change (Z.pow_pos a (Pos.of_succ_nat (length xs))) with
      (a ^ Z.of_nat (S (length xs))).
    rewrite Nat2Z.inj_succ.
    rewrite Z.pow_succ_r by lia.
    rewrite <-
      (Z.mul_mod_idemp_r ((a * x) mod p)
        (fold_right Z.mul 1 (map (fun x0 => (a * x0) mod p) xs)) p)
      by exact Hp.
    rewrite IH.
    rewrite <-
      (Z.mul_mod (a * x) (a ^ Z.of_nat (length xs) *
        fold_right Z.mul 1 xs) p) by exact Hp.
    replace
      ((a * x) * (a ^ Z.of_nat (length xs) * fold_right Z.mul 1 xs))
      with
      ((a * a ^ Z.of_nat (length xs)) *
        (x * fold_right Z.mul 1 xs)) by ring.
    reflexivity.
Qed.
Lemma mod_eq_divide_sub__complete_pivots :
  forall p x y,
    p <> 0 -> x mod p = y mod p -> (p | x - y).
Proof.
  intros p x y Hp Hxy.
  apply Zmod_divide; [exact Hp|].
  rewrite Zminus_mod, Hxy, Z.sub_diag.
  apply Z.mod_0_l; exact Hp.
Qed.
Lemma divide_sub_mod_eq_one__complete_pivots :
  forall p x,
    p <> 0 -> (p | x - 1) -> x mod p = 1 mod p.
Proof.
  intros p x Hp Hdiv.
  destruct Hdiv as [k Hk].
  replace x with (1 + k * p) by lia.
  rewrite Z.mod_add by exact Hp.
  reflexivity.
Qed.
Lemma lucas_residues_length__complete_pivots :
  forall p,
    1 < p ->
    Z.of_nat (length (map Z.of_nat (seq 1 (Z.to_nat (p - 1))))) =
    p - 1.
Proof.
  intros p Hp.
  rewrite length_map, length_seq.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.
Lemma fermat_little_prime__complete_pivots :
  forall p a,
    prime p -> 0 < a < p ->
    a ^ (p - 1) mod p = 1 mod p.
Proof.
  intros p a Hp Ha.
  pose proof (prime_ge_2 p Hp) as Hp2.
  set (residues := map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
  set (P := fold_right Z.mul 1 residues).
  pose proof
    (lucas_residues_mul_permutation__complete_pivots p a Hp Ha)
    as Hperm.
  fold residues in Hperm.
  pose proof (fold_right_Zmul_permutation__complete_pivots _ _ Hperm)
    as Hprod_eq.
  pose proof (fold_right_Zmul_map_mod__complete_pivots p a residues
    ltac:(lia)) as Hmap_mod.
  rewrite Hprod_eq in Hmap_mod.
  assert (Hlength : Z.of_nat (length residues) = p - 1).
  { subst residues.
    apply lucas_residues_length__complete_pivots; lia. }
  rewrite Hlength in Hmap_mod.
  fold P in Hmap_mod.
  assert (Hmod : (a ^ (p - 1) * P) mod p = P mod p).
  { symmetry. exact Hmap_mod. }
  assert (Hdiv : (p | (a ^ (p - 1) - 1) * P)).
  { replace ((a ^ (p - 1) - 1) * P)
      with (a ^ (p - 1) * P - P) by ring.
    apply mod_eq_divide_sub__complete_pivots; [lia|exact Hmod]. }
  assert (Hrel : rel_prime p P).
  { apply prime_rel_prime; [exact Hp|].
    subst P residues.
    apply prime_product_not_divisible__complete_pivots; [exact Hp|].
    apply Forall_forall.
    intros x Hx.
    apply in_lucas_residues__complete_pivots in Hx; lia. }
  assert (Hdiv' : (p | a ^ (p - 1) - 1)).
  { replace ((a ^ (p - 1) - 1) * P)
      with (P * (a ^ (p - 1) - 1)) in Hdiv by ring.
    exact (Gauss p P (a ^ (p - 1) - 1) Hdiv Hrel). }
  apply divide_sub_mod_eq_one__complete_pivots; [lia|exact Hdiv'].
Qed.
Lemma bird_inverse_general__complete_pivots : forall modulus base,
  prime modulus -> 0 < base < modulus ->
  (base * (base ^ (modulus-2) mod modulus)) mod modulus = 1 mod modulus.
Proof.
  intros modulus base Hprime Hbase.
  pose proof (prime_ge_2 modulus Hprime) as Hmodulus.
  rewrite (Z.mul_mod_idemp_r base (base ^ (modulus-2)) modulus) by lia.
  rewrite <- (Z.pow_succ_r base (modulus-2) ltac:(lia)).
  replace (Z.succ (modulus-2)) with (modulus-1) by lia.
  apply fermat_little_prime__complete_pivots; assumption.
Qed.
Lemma bird_inverse_unit__complete_pivots : forall p,
  1 <= p <= 1000000006 ->
  (p * (p ^ 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
  intros p Hp.
  exact (bird_inverse_general__complete_pivots 1000000007 p
    bird_mod_prime__complete_pivots ltac:(lia)).
Qed.
Lemma bird_power_inverse_product__complete_pivots : forall a b e,
  0 <= e -> (a*b) mod 1000000007 = 1 ->
  (a^e * b^e) mod 1000000007 = 1.
Proof.
  intros a b e He Hab.
  replace e with (Z.of_nat (Z.to_nat e)) by lia.
  generalize (Z.to_nat e). intro k. induction k as [|k IH].
  - rewrite !Z.pow_0_r. reflexivity.
  - rewrite Nat2Z.inj_succ. rewrite !Z.pow_succ_r by lia.
    replace ((a * a ^ Z.of_nat k) * (b * b ^ Z.of_nat k)) with
      ((a*b) * (a ^ Z.of_nat k * b ^ Z.of_nat k)) by ring.
    rewrite Z.mul_mod by lia. rewrite Hab, IH. reflexivity.
Qed.
Lemma bird_power_cancel__complete_pivots : forall a b u v,
  0 <= u <= v -> (a*b) mod 1000000007 = 1 ->
  (a^v * b^u) mod 1000000007 = a^(v-u) mod 1000000007.
Proof.
  intros a b u v Huv Hab.
  replace (a^v) with (a^(v-u) * a^u).
  2: { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  replace ((a^(v-u)*a^u)*b^u) with (a^(v-u)*(a^u*b^u)) by ring.
  rewrite <- Z.mul_mod_idemp_r by lia.
  rewrite bird_power_inverse_product__complete_pivots by (try lia; exact Hab).
  rewrite Z.mul_1_r. reflexivity.
Qed.
Lemma bird_signed_algebra__complete_pivots : forall a b x y,
  (a*b) mod 1000000007 = 1 ->
  ((if 0 <=? x then a^x else b^(-x)) *
   (if 0 <=? y then a^y else b^(-y))) mod 1000000007 =
  (if 0 <=? x+y then a^(x+y) else b^(-(x+y))) mod 1000000007.
Proof.
  intros a b x y Hab.
  assert (Hba : (b*a) mod 1000000007 = 1) by (rewrite Z.mul_comm; exact Hab).
  destruct (0 <=? x) eqn:Hx; destruct (0 <=? y) eqn:Hy;
    destruct (0 <=? x+y) eqn:Hxy;
    try apply Z.leb_le in Hx; try apply Z.leb_gt in Hx;
    try apply Z.leb_le in Hy; try apply Z.leb_gt in Hy;
    try apply Z.leb_le in Hxy; try apply Z.leb_gt in Hxy; try lia.
  - rewrite Z.pow_add_r by lia. reflexivity.
  - rewrite (bird_power_cancel__complete_pivots a b (-y) x) by (try lia; exact Hab).
    replace (x - -y) with (x+y) by lia. reflexivity.
  - rewrite Z.mul_comm.
    rewrite (bird_power_cancel__complete_pivots b a x (-y)) by (try lia; exact Hba).
    replace (-y-x) with (-(x+y)) by lia. reflexivity.
  - rewrite Z.mul_comm.
    rewrite (bird_power_cancel__complete_pivots a b (-x) y) by (try lia; exact Hab).
    replace (y - -x) with (x+y) by lia. reflexivity.
  - rewrite (bird_power_cancel__complete_pivots b a y (-x)) by (try lia; exact Hba).
    replace (-x-y) with (-(x+y)) by lia. reflexivity.
  - replace (-(x+y)) with (-x+-y) by lia.
    rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Lemma bird_signed_power_laws__complete_pivots : forall p,
  1 <= p <= 1000000006 ->
  (forall x y, (BirdPower p x * BirdPower p y) mod 1000000007 = BirdPower p (x+y)) /\
  BirdPower p 0 = 1.
Proof.
  intros p Hp. split.
  - intros x y. unfold BirdPower.
    rewrite <- Z.mul_mod by lia.
    apply bird_signed_algebra__complete_pivots.
    apply bird_inverse_unit__complete_pivots. exact Hp.
  - unfold BirdPower. reflexivity.
Qed.
Lemma bird_erase_closure_incl__complete_pivots : forall m b alive next,
  clos_refl_trans (list Z) (BirdErase m b) alive next -> incl next alive.
Proof.
  intros m b alive next Hp. induction Hp.
  - destruct H as [i [_ ->]]. intros j Hj. apply in_remove in Hj. tauto.
  - intros j Hj. exact Hj.
  - intros j Hj. apply IHHp1. apply IHHp2. exact Hj.
Qed.
Lemma bird_erasable_left_block__complete_pivots : forall m k b lb left right i,
  1 <= k <= m -> Forall (fun j => 1 <= j < k) left ->
  Forall (fun j => k < j <= m) right ->
  (forall j, 1 <= j < k -> Znth (j-1) lb 0 = Znth (j-1) b 0) ->
  1 <= i < k ->
  (BirdErasable m b (left ++ k::right) i <-> BirdErasable (k-1) lb left i).
Proof.
  intros m k b lb left right i Hk Hleft Hright Hmem Hi.
  assert (Hlbound : forall j, In j left -> 1 <= j < k).
  { intros j Hj. apply Forall_forall with (x:=j) in Hleft; assumption. }
  assert (Hrbound : forall j, In j right -> k < j <= m).
  { intros j Hj. apply Forall_forall with (x:=j) in Hright; assumption. }
  split.
  - intros [Hin [l [r [Hl [Hr [Hlr [Hnear Hvalue]]]]]]].
    assert (Hlin : In i left).
    { apply in_app_or in Hin as [Hin|[Hin|Hin]]; [exact Hin|lia|].
      specialize (Hrbound i Hin). lia. }
    assert (Hrlimit : r <= k).
    { destruct (Z_le_dec r k); [assumption|].
      pose proof (Hnear k ltac:(apply in_or_app; right; left; reflexivity) ltac:(lia)). lia. }
    split; [exact Hlin|]. exists l,r. split.
    + destruct Hl as [Hl|Hl]; [left; exact Hl|].
      right. apply in_app_or in Hl as [Hl|[Hl|Hl]]; [exact Hl|lia|].
      specialize (Hrbound l Hl). lia.
    + split.
      * destruct (Z.eq_dec r k) as [->|Hrk]; [left; lia|].
        right. destruct Hr as [Hr|Hr]; [lia|].
        apply in_app_or in Hr as [Hr|[Hr|Hr]]; [exact Hr|lia|].
        specialize (Hrbound r Hr). lia.
      * split; [exact Hlr|]. split.
        -- intros j Hj Hji. apply Hnear; [apply in_or_app; left; exact Hj|exact Hji].
        -- rewrite Hmem by exact Hi. exact Hvalue.
  - intros [Hin [l [r [Hl [Hr [Hlr [Hnear Hvalue]]]]]]].
    assert (Hllimit : 0 <= l < k).
    { destruct Hl as [->|Hl]; [lia|specialize (Hlbound l Hl); lia]. }
    assert (Hrlimit : r <= k).
    { destruct Hr as [Hr|Hr]; [lia|specialize (Hlbound r Hr); lia]. }
    split; [apply in_or_app; left; exact Hin|]. exists l,r. split.
    + destruct Hl as [Hl|Hl]; [left; exact Hl|right; apply in_or_app; left; exact Hl].
    + split.
      * destruct Hr as [Hr|Hr].
        -- right. apply in_or_app. right. left. lia.
        -- right. apply in_or_app. left. exact Hr.
      * split; [exact Hlr|]. split.
        -- intros j Hj Hji. apply in_app_or in Hj as [Hj|[Hj|Hj]].
           ++ apply Hnear; assumption.
           ++ lia.
           ++ specialize (Hrbound j Hj). lia.
        -- rewrite <- Hmem by exact Hi. exact Hvalue.
Qed.
Lemma bird_remove_app__complete_pivots : forall (left right : list Z) i,
  remove Z.eq_dec i (left ++ right) =
  remove Z.eq_dec i left ++ remove Z.eq_dec i right.
Proof.
  intros left right i. induction left as [|x xs IH]; simpl; [reflexivity|].
  destruct (Z.eq_dec i x); simpl; rewrite IH; reflexivity.
Qed.
Lemma bird_remove_absent__complete_pivots : forall (alive : list Z) i,
  ~ In i alive -> remove Z.eq_dec i alive = alive.
Proof.
  intros alive i Hnot. induction alive as [|x xs IH]; simpl; [reflexivity|].
  destruct (Z.eq_dec i x) as [Hix|Hix].
  - exfalso. apply Hnot. left. symmetry. exact Hix.
  - rewrite IH; [reflexivity|]. intro Hin. apply Hnot. right. exact Hin.
Qed.
Lemma bird_left_step_lift__complete_pivots : forall m k b lb left next right,
  1 <= k <= m -> Forall (fun j => 1 <= j < k) left ->
  Forall (fun j => k < j <= m) right ->
  (forall j, 1 <= j < k -> Znth (j-1) lb 0 = Znth (j-1) b 0) ->
  BirdLeftErase (k-1) lb left next ->
  BirdLeftErase m b (left ++ k::right) (next ++ k::right).
Proof.
  intros m k b lb left next right Hk Hl Hr Hmem [i [Hei [Hleast ->]]].
  assert (Hi : 1 <= i < k).
  { apply Forall_forall with (x:=i) in Hl; [exact Hl|exact (proj1 Hei)]. }
  exists i. split.
  - apply (proj2 (bird_erasable_left_block__complete_pivots m k b lb left right i
      Hk Hl Hr Hmem Hi)). exact Hei.
  - split.
    + intros j Hej. destruct (Z_lt_dec j k) as [Hjk|Hjk]; [|lia].
      assert (Hj : 1 <= j < k).
      { destruct Hej as [Hj _]. apply in_app_or in Hj as [Hj|[Hj|Hj]].
        - apply Forall_forall with (x:=j) in Hl; assumption.
        - lia.
        - apply Forall_forall with (x:=j) in Hr; [lia|exact Hj]. }
      apply Hleast. apply (proj1 (bird_erasable_left_block__complete_pivots
        m k b lb left right j Hk Hl Hr Hmem Hj)). exact Hej.
    + rewrite bird_remove_app__complete_pivots. simpl.
      destruct (Z.eq_dec i k); [lia|].
      rewrite (bird_remove_absent__complete_pivots right i); [reflexivity|].
      intro Hin. apply Forall_forall with (x:=i) in Hr; [lia|exact Hin].
Qed.
Lemma bird_erasable_right_shift__complete_pivots : forall m k b rb right i,
  1 <= k -> 1 <= i <= m -> Forall (fun j => 1 <= j <= m) right ->
  (forall j, 1 <= j <= m -> Znth (j+k-1) b 0 = Znth (j-1) rb 0 + k) ->
  (BirdErasable m rb right i <->
   BirdErasable (m+k) b (k :: map (fun j => j+k) right) (i+k)).
Proof.
  intros m k b rb right i Hk Hi Hr Hmem.
  assert (Hrbound : forall j, In j right -> 1 <= j <= m).
  { intros j Hj. apply Forall_forall with (x:=j) in Hr; assumption. }
  split.
  - intros [Hin [l [r [Hl [Hrr [Hlr [Hnear Hvalue]]]]]]].
    assert (Hl0 : 0 <= l).
    { destruct Hl as [->|Hl]; [lia|specialize (Hrbound l Hl); lia]. }
    split; [right; exact (in_map (fun j => j+k) right i Hin)|]. exists (l+k),(r+k). split.
    + right. destruct Hl as [->|Hl]; [left; lia|right; exact (in_map (fun j => j+k) right l Hl)].
    + split.
      * destruct Hrr as [->|Hrr]; [left; lia|right; right; exact (in_map (fun j => j+k) right r Hrr)].
      * split; [lia|]. split.
        -- intros j [Hj|Hj] Hji; [lia|].
           apply in_map_iff in Hj as [x [Hx HxIn]]. subst j.
           specialize (Hnear x HxIn ltac:(lia)). lia.
        -- rewrite Hmem by exact Hi. lia.
  - intros [Hin [l [r [Hl [Hrr [Hlr [Hnear Hvalue]]]]]]].
    assert (Hlin : In i right).
    { destruct Hin as [Hin|Hin]; [lia|].
      apply in_map_iff in Hin as [x [Hx Hin]]. assert (x=i) by lia. subst x. exact Hin. }
    assert (Hllimit : k <= l).
    { destruct (Z_le_dec k l); [assumption|].
      pose proof (Hnear k (or_introl eq_refl) ltac:(lia)). lia. }
    split; [exact Hlin|]. exists (l-k),(r-k). split.
    + destruct (Z.eq_dec l k) as [Hlk|Hlk]; [left; lia|].
      right. destruct Hl as [Hl|[Hl|Hl]]; [lia|lia|].
      apply in_map_iff in Hl as [x [Hx Hlmember]].
      replace (l-k) with x by lia. exact Hlmember.
    + split.
      * destruct Hrr as [Hrr|[Hrr|Hrr]]; [left; lia|lia|].
        right. apply in_map_iff in Hrr as [x [Hx Hrmember]].
        replace (r-k) with x by lia. exact Hrmember.
      * split; [lia|]. split.
        -- intros j Hj Hji.
           specialize (Hnear (j+k) (or_intror (in_map (fun j => j+k) right j Hj)) ltac:(lia)).
           lia.
        -- rewrite Hmem in Hvalue by exact Hi. lia.
Qed.
Lemma bird_remove_map_shift__complete_pivots : forall (right : list Z) i k,
  remove Z.eq_dec (i+k) (map (fun j => j+k) right) =
  map (fun j => j+k) (remove Z.eq_dec i right).
Proof.
  induction right as [|x xs IH]; intros i k; simpl; [reflexivity|].
  destruct (Z.eq_dec (i+k) (x+k)) as [Hsum|Hsum];
    destruct (Z.eq_dec i x) as [Heq|Heq]; simpl; try lia;
    rewrite IH; reflexivity.
Qed.
Lemma bird_fixed_pivot_not_erasable__complete_pivots : forall m k b right t,
  1 <= k -> 1 <= t -> In t right ->
  Znth (k-1) b 0 >= t+k ->
  ~ BirdErasable (m+k) b (k :: map (fun j => j+k) right) k.
Proof.
  intros m k b right t Hk Ht Htin Hvalue
    [_ [l [r [Hl [Hr [Hlr [Hnear Hmem]]]]]]].
  assert (Hrle : r <= t+k).
  { destruct (Z_le_dec r (t+k)); [assumption|].
    pose proof (Hnear (t+k)
      (or_intror (in_map (fun j => j+k) right t Htin)) ltac:(lia)). lia. }
  lia.
Qed.
Lemma bird_right_step_lift__complete_pivots : forall m k b rb right next t,
  1 <= k -> Forall (fun j => 1 <= j <= m) right ->
  (forall j, 1 <= j <= m -> Znth (j+k-1) b 0 = Znth (j-1) rb 0 + k) ->
  In t right -> 1 <= t -> Znth (k-1) b 0 >= t+k ->
  BirdLeftErase m rb right next ->
  BirdLeftErase (m+k) b (k::map (fun j => j+k) right)
    (k::map (fun j => j+k) next).
Proof.
  intros m k b rb right next t Hk Hr Hmem Htin Ht Hvalue [i [Hei [Hleast ->]]].
  assert (Hi : 1 <= i <= m).
  { apply Forall_forall with (x:=i) in Hr; [exact Hr|exact (proj1 Hei)]. }
  exists (i+k). split.
  - apply (proj1 (bird_erasable_right_shift__complete_pivots m k b rb right i
      Hk Hi Hr Hmem)). exact Hei.
  - split.
    + intros j Hej. destruct (proj1 Hej) as [Hj|Hj].
      * subst j. exfalso.
        apply (bird_fixed_pivot_not_erasable__complete_pivots m k b right t Hk Ht Htin Hvalue Hej).
      * apply in_map_iff in Hj as [x [Hx Hxin]]. subst j.
        assert (Hxbound : 1 <= x <= m).
        { apply Forall_forall with (x:=x) in Hr; assumption. }
        assert (Hxe : BirdErasable m rb right x).
        { apply (proj2 (bird_erasable_right_shift__complete_pivots m k b rb right x
            Hk Hxbound Hr Hmem)). exact Hej. }
        specialize (Hleast x Hxe). lia.
    + simpl. destruct (Z.eq_dec (i+k) k); [lia|].
      rewrite bird_remove_map_shift__complete_pivots. reflexivity.
Qed.
Lemma bird_Zrange_split__complete_pivots : forall lo mid hi,
  lo <= mid <= hi -> Zrange lo hi = Zrange lo mid ++ Zrange mid hi.
Proof.
  intros lo mid hi Hbounds. unfold Zrange.
  replace (Z.to_nat (hi-lo)) with
    (Z.to_nat (mid-lo) + Z.to_nat (hi-mid))%nat by lia.
  rewrite Zrange_aux_app.
  replace (lo + Z.of_nat (Z.to_nat (mid-lo))) with mid by lia. reflexivity.
Qed.
Lemma bird_left_closure_lift__complete_pivots : forall m k b lb left next right,
  1 <= k <= m -> Forall (fun j => k < j <= m) right ->
  (forall j, 1 <= j < k -> Znth (j-1) lb 0 = Znth (j-1) b 0) ->
  clos_refl_trans (list Z) (BirdLeftErase (k-1) lb) left next ->
  Forall (fun j => 1 <= j < k) left ->
  clos_refl_trans (list Z) (BirdLeftErase m b)
    (left ++ k::right) (next ++ k::right).
Proof.
  intros m k b lb left next right Hk Hr Hmem Hp.
  induction Hp; intro Hl.
  - apply rt_step. eapply bird_left_step_lift__complete_pivots; eassumption.
  - apply rt_refl.
  - eapply rt_trans; [apply IHHp1; exact Hl|].
    apply IHHp2.
    assert (Hxl : Forall (fun j => 1 <= j <= k-1) x).
    { apply Forall_forall. intros j Hj.
      apply Forall_forall with (x:=j) in Hl; [lia|exact Hj]. }
    pose proof (bird_erase_closure_bounds__complete_pivots (k-1) lb x y
      (bird_left_closure_forget__complete_pivots (k-1) lb x y Hp1) Hxl) as Hyl.
    apply Forall_forall. intros j Hj.
    apply Forall_forall with (x:=j) in Hyl; [lia|exact Hj].
Qed.
Lemma bird_endpoint_closure_project__complete_pivots : forall m b lb left,
  1 <= m ->
  (forall j, 1 <= j < m -> Znth (j-1) lb 0 = Znth (j-1) b 0) ->
  clos_refl_trans (list Z) (BirdLeftErase m b) (left ++ [m]) [m] ->
  Forall (fun j => 1 <= j < m) left ->
  clos_refl_trans (list Z) (BirdLeftErase (m-1) lb) left (@nil Z).
Proof.
  intros m b lb left Hm Hmem Hp.
  apply clos_rt_rt1n in Hp.
  remember (left ++ [m]) as whole eqn:Hwhole.
  remember [m] as terminal eqn:Hterminal in Hp.
  revert left Hwhole Hterminal.
  induction Hp as [whole|whole next last Hedge Hpath IH]; intros left Hwhole Hterminal Hl.
  - assert (Hlen : List.length left = 0%nat).
    { rewrite Hterminal in Hwhole.
      apply (f_equal (@List.length Z)) in Hwhole.
      rewrite length_app in Hwhole. simpl in Hwhole. lia. }
    apply length_zero_iff_nil in Hlen. subst left. apply rt_refl.
  - subst whole. destruct Hedge as [i [Hei [Hleast Hnext]]].
    assert (Hmn : In m next).
    { pose proof (bird_erase_closure_incl__complete_pivots m b next last
        (bird_left_closure_forget__complete_pivots m b next last
          (clos_rt1n_rt _ _ _ _ Hpath))) as Hincl.
      apply Hincl. rewrite Hterminal. left. reflexivity. }
    assert (Him : i <> m).
    { rewrite Hnext in Hmn. apply in_remove in Hmn as [_ Hneq]. congruence. }
    assert (Hi : 1 <= i < m).
    { pose proof (proj1 Hei) as Hin. apply in_app_or in Hin as [Hin|Hin].
      - apply Forall_forall with (x:=i) in Hl; assumption.
      - simpl in Hin. destruct Hin as [Hin|Hin]; [congruence|contradiction]. }
    assert (Hsmall : BirdLeftErase (m-1) lb left (remove Z.eq_dec i left)).
    { exists i. split.
      - apply (proj1 (bird_erasable_left_block__complete_pivots m m b lb left (@nil Z) i
          ltac:(lia) Hl (Forall_nil _) Hmem Hi)). exact Hei.
      - split; [|reflexivity]. intros j Hej.
        assert (Hj : 1 <= j < m).
        { apply Forall_forall with (x:=j) in Hl; [exact Hl|exact (proj1 Hej)]. }
        apply Hleast. apply (proj2 (bird_erasable_left_block__complete_pivots
          m m b lb left (@nil Z) j ltac:(lia) Hl (Forall_nil _) Hmem Hj)). exact Hej. }
    eapply rt_trans; [apply rt_step; exact Hsmall|].
    apply IH with (left:=remove Z.eq_dec i left).
    + rewrite Hnext, bird_remove_app__complete_pivots. simpl.
      destruct (Z.eq_dec i m); [contradiction|reflexivity].
    + exact Hterminal.
    + apply Forall_forall. intros j Hj. apply in_remove in Hj as [Hj _].
      apply Forall_forall with (x:=j) in Hl; assumption.
Qed.
Lemma bird_right_closure_lift__complete_pivots : forall m k b rb right next t,
  1 <= k ->
  (forall j, 1 <= j <= m -> Znth (j+k-1) b 0 = Znth (j-1) rb 0 + k) ->
  1 <= t -> Znth (k-1) b 0 >= t+k ->
  clos_refl_trans (list Z) (BirdLeftErase m rb) right next ->
  Forall (fun j => 1 <= j <= m) right -> In t next ->
  clos_refl_trans (list Z) (BirdLeftErase (m+k) b)
    (k::map (fun j => j+k) right) (k::map (fun j => j+k) next).
Proof.
  intros m k b rb right next t Hk Hmem Ht Hvalue Hp.
  induction Hp; intros Hr Htin.
  - apply rt_step. eapply bird_right_step_lift__complete_pivots; try eassumption.
    apply (bird_erase_closure_incl__complete_pivots m rb x y
      (rt_step _ _ _ _ (bird_left_erase_forget__complete_pivots m rb x y H))).
    exact Htin.
  - apply rt_refl.
  - assert (Hty : In t y).
    { apply (bird_erase_closure_incl__complete_pivots m rb y z
        (bird_left_closure_forget__complete_pivots m rb y z Hp2)). exact Htin. }
    eapply rt_trans.
    + apply IHHp1; assumption.
    + apply IHHp2; [|exact Htin].
      apply (bird_erase_closure_bounds__complete_pivots m rb x y
        (bird_left_closure_forget__complete_pivots m rb x y Hp1) Hr).
Qed.
Lemma bird_Zrange_shift__complete_pivots : forall lo hi k,
  map (fun j => j+k) (Zrange lo hi) = Zrange (lo+k) (hi+k).
Proof.
  intros lo hi k. unfold Zrange.
  replace (hi+k-(lo+k)) with (hi-lo) by lia.
  generalize (Z.to_nat (hi-lo)). intro size. revert lo.
  induction size as [|size IH]; intro lo; simpl; [reflexivity|].
  rewrite IH. replace (lo+1+k) with (lo+k+1) by lia. reflexivity.
Qed.
Lemma bird_Zrange_cons__complete_pivots : forall lo hi,
  lo < hi -> Zrange lo hi = lo :: Zrange (lo+1) hi.
Proof.
  intros lo hi Hlt. unfold Zrange.
  replace (Z.to_nat (hi-lo)) with (S (Z.to_nat (hi-(lo+1)))) by lia.
  reflexivity.
Qed.
Lemma bird_singleton_erasable__complete_pivots : forall m b i,
  1 <= i <= m -> 1 <= Znth (i-1) b 0 <= m -> BirdErasable m b [i] i.
Proof.
  intros m b i Hi Hv. split; [left; reflexivity|]. exists 0,(m+1).
  split; [left; reflexivity|]. split; [left; reflexivity|].
  split; [lia|]. split; [intros j [Hj|Hj] Hji; [congruence|contradiction]|lia].
Qed.
Lemma bird_pivot_construct_interior__complete_pivots : forall m k b lb rb t,
  1 <= k < m ->
  (forall j, 1 <= j < k -> Znth (j-1) lb 0 = Znth (j-1) b 0) ->
  (forall j, 1 <= j <= m-k -> Znth (j+k-1) b 0 = Znth (j-1) rb 0+k) ->
  clos_refl_trans (list Z) (BirdErase (k-1) lb) (Zrange 1 k) (@nil Z) ->
  BirdLastPivot (m-k) rb t ->
  1 <= Znth (k-1) b 0 <= m -> Znth (k-1) b 0 >= t+k ->
  BirdLastPivot m b k.
Proof.
  intros m k b lb rb t Hk Hleftmem Hrightmem Hleftcomplete
    [Ht [Hrightprefix Hrightfinal]] Hvalue Hthreshold.
  assert (Hlbound : Forall (fun j => 1 <= j <= k-1) (Zrange 1 k)).
  { apply Forall_forall. intros j Hj. apply In_Zrange in Hj. lia. }
  pose proof (bird_left_erase_completion__complete_pivots (k-1) lb
    (Zrange 1 k) Hlbound Hleftcomplete) as Hleftcanonical.
  assert (Hrightbound : Forall (fun j => 1 <= j <= m-k) (Zrange 1 (m-k+1))).
  { apply Forall_forall. intros j Hj. apply In_Zrange in Hj. lia. }
  assert (Hfullright : Forall (fun j => k < j <= m)
    (map (fun j => j+k) (Zrange 1 (m-k+1)))).
  { apply Forall_forall. intros j Hj. apply in_map_iff in Hj as [x [Hx Hin]].
    subst j. apply In_Zrange in Hin. lia. }
  assert (Hinit : Zrange 1 (m+1) = Zrange 1 k ++
    k::map (fun j => j+k) (Zrange 1 (m-k+1)) ).
  { rewrite bird_Zrange_shift__complete_pivots.
    replace (1+k) with (k+1) by lia. replace (m-k+1+k) with (m+1) by lia.
    rewrite <- bird_Zrange_cons__complete_pivots by lia.
    apply bird_Zrange_split__complete_pivots. lia. }
  split; [lia|]. split; [|apply bird_singleton_erasable__complete_pivots; lia].
  rewrite Hinit.
  eapply rt_trans with (y:=k::map (fun j => j+k) (Zrange 1 (m-k+1))).
  - change (clos_refl_trans (list Z) (BirdLeftErase m b)
      (Zrange 1 k ++ k::map (fun j => j+k) (Zrange 1 (m-k+1)))
      ((@nil Z) ++ k::map (fun j => j+k) (Zrange 1 (m-k+1)))).
    eapply bird_left_closure_lift__complete_pivots; try eassumption; try lia.
    apply Forall_forall. intros j Hj. apply In_Zrange in Hj. exact Hj.
  - eapply rt_trans with (y:=k::[t+k]).
    + replace m with ((m-k)+k) at 1 by lia.
      change (clos_refl_trans (list Z) (BirdLeftErase (m-k+k) b)
        (k::map (fun j => j+k) (Zrange 1 (m-k+1)))
        (k::map (fun j => j+k) [t])).
      eapply bird_right_closure_lift__complete_pivots; try eassumption; try lia.
      left. reflexivity.
    + apply rt_step.
      replace m with ((m-k)+k) at 1 by lia.
      change (BirdLeftErase (m-k+k) b (k::map (fun j => j+k) [t])
        (k::map (fun j => j+k) (@nil Z))).
      eapply bird_right_step_lift__complete_pivots with (t:=t); try eassumption; try lia.
      * constructor; [exact Ht|constructor].
      * left. reflexivity.
      * exists t. split; [exact Hrightfinal|]. split.
        -- intros j Hj. destruct (proj1 Hj) as [Hjt|Hjfalse]; [lia|contradiction].
        -- simpl. destruct (Z.eq_dec t t); [reflexivity|contradiction].
Qed.
Lemma bird_complete_table_pivot_step__complete_pivots : forall p n row k fs gs,
  1 <= k <= row -> row <= n ->
  Zlength fs = n+2 -> Zlength gs = n+2 ->
  BirdCompleteTable p n row k fs gs ->
  BirdCompleteTable p n row (k+1)
    (replace_Znth row ((Znth row fs 0 + BirdPivotWeight p row k) mod 1000000007) fs)
    (replace_Znth row ((Znth row gs 0 + BirdPivotWeight p row k *
      BirdChoiceWeight p k (row+1)) mod 1000000007) gs).
Proof.
  intros p n row k fs gs Hk Hrow Hflen Hglen
    [Hf0 [Hg0 [Hprefix [Hactive [Hsuffix Hranges]]]]].
  unfold BirdCompleteTable.
  split.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hf0.
  - split.
    + rewrite Znth_replace_Znth_Diff by lia. exact Hg0.
    + split.
      * intros m Hm. rewrite !Znth_replace_Znth_Diff by lia. apply Hprefix. exact Hm.
      * split.
        -- intro Hrn. rewrite !Znth_replace_Znth_Same by lia.
           destruct (Hactive Hrn) as [Hf Hg]. rewrite Hf,Hg.
           destruct (bird_pivot_partial_steps__complete_pivots p row k Hk) as [Hfp Hgp].
           split; symmetry; assumption.
        -- split.
           ++ intros m Hm. rewrite !Znth_replace_Znth_Diff by lia. apply Hsuffix. exact Hm.
           ++ intros m Hm. destruct (Z.eq_dec row m) as [Heq|Heq].
              ** subst m. rewrite !Znth_replace_Znth_Same by lia.
                 split; apply Z.mod_pos_bound; lia.
              ** rewrite !Znth_replace_Znth_Diff by lia. apply Hranges. exact Hm.
Qed.
Lemma bird_erased_value_bounds__complete_pivots : forall m b alive next i,
  clos_refl_trans (list Z) (BirdErase m b) alive next ->
  Forall (fun j => 1 <= j <= m) alive ->
  In i alive -> ~ In i next -> 1 <= Znth (i-1) b 0 <= m.
Proof.
  intros m b alive next i Hp. induction Hp; intros Hb Hi Hnot.
  - destruct H as [j [Hej ->]].
    assert (Hij : i=j).
    { destruct (Z.eq_dec i j); [assumption|].
      exfalso. apply Hnot. apply in_in_remove; assumption. }
    subst j. destruct Hej as [_ [l [r [Hl [Hr [Hlr [Hnear Hvalue]]]]]]].
    assert (Hl0 : 0 <= l).
    { destruct Hl as [->|Hl]; [lia|].
      apply Forall_forall with (x:=l) in Hb; [lia|exact Hl]. }
    assert (Hrm : r <= m+1).
    { destruct Hr as [->|Hr]; [lia|].
      apply Forall_forall with (x:=r) in Hb; [lia|exact Hr]. }
    lia.
  - contradiction.
  - destruct (prop_dec (In i y)) as [Hiy|Hiy].
    + apply IHHp2; [|exact Hiy|exact Hnot].
      apply (bird_erase_closure_bounds__complete_pivots m b x y Hp1 Hb).
    + apply IHHp1; assumption.
Qed.
Lemma bird_complete_value_bounds__complete_pivots : forall m b,
  0 <= m -> Zlength b = m ->
  clos_refl_trans (list Z) (BirdErase m b) (Zrange 1 (m+1)) (@nil Z) ->
  Forall (fun x => 1 <= x < m+1) b.
Proof.
  intros m b Hm Hlen Hp.
  assert (Hb : Forall (fun j => 1 <= j <= m) (Zrange 1 (m+1))).
  { apply Forall_forall. intros j Hj. apply In_Zrange in Hj. lia. }
  apply Forall_forall. intros x Hx.
  apply In_nth with (d:=0) in Hx as [j [Hj Hnth]].
  assert (Hjbound : 1 <= Z.of_nat j+1 <= m).
  { rewrite Zlength_correct in Hlen. lia. }
  pose proof (bird_erased_value_bounds__complete_pivots m b (Zrange 1 (m+1))
    (@nil Z) (Z.of_nat j+1) Hp Hb ltac:(apply In_Zrange; lia) ltac:(simpl; tauto)) as Hv.
  unfold Znth in Hv.
  replace (Z.to_nat (Z.of_nat j+1-1)) with j in Hv by lia.
  rewrite Hnth in Hv. lia.
Qed.
Lemma bird_pivot_construct_endpoint__complete_pivots : forall m b lb,
  1 <= m ->
  (forall j, 1 <= j < m -> Znth (j-1) lb 0 = Znth (j-1) b 0) ->
  clos_refl_trans (list Z) (BirdErase (m-1) lb) (Zrange 1 m) (@nil Z) ->
  1 <= Znth (m-1) b 0 <= m -> BirdLastPivot m b m.
Proof.
  intros m b lb Hm Hmem Hcomplete Hvalue.
  assert (Hb : Forall (fun j => 1 <= j <= m-1) (Zrange 1 m)).
  { apply Forall_forall. intros j Hj. apply In_Zrange in Hj. lia. }
  pose proof (bird_left_erase_completion__complete_pivots (m-1) lb
    (Zrange 1 m) Hb Hcomplete) as Hcanonical.
  split; [lia|]. split; [|apply bird_singleton_erasable__complete_pivots; lia].
  assert (Hrange : Zrange 1 (m+1) = Zrange 1 m ++ [m]).
  { rewrite (bird_Zrange_split__complete_pivots 1 m (m+1)) by lia.
    f_equal. unfold Zrange.
    replace (m+1-m) with 1 by lia. simpl. reflexivity. }
  rewrite Hrange.
  change (clos_refl_trans (list Z) (BirdLeftErase m b)
    (Zrange 1 m ++ m::(@nil Z)) ((@nil Z) ++ m::(@nil Z))).
  eapply bird_left_closure_lift__complete_pivots; try eassumption; try lia.
  - constructor.
  - apply Forall_forall. intros j Hj. apply In_Zrange in Hj. exact Hj.
Qed.
Lemma bird_sum_shift__complete_pivots : forall (b : list Z) k,
  ListLib.sum (map (fun x => x+k) b) = ListLib.sum b + k * Zlength b.
Proof.
  induction b as [|x xs IH]; intro k.
  - change (0 = 0 + k*0). ring.
  - change (x+k+ListLib.sum (map (fun x => x+k) xs) =
      x+ListLib.sum xs+k*Zlength (x::xs)).
    rewrite Zlength_cons, IH. ring.
Qed.
Lemma bird_triangle_double__complete_pivots : forall n,
  2 * (n*(n+1)/2) = n*(n+1).
Proof.
  intro n.
  assert (Heven : Z.even (n*(n+1)) = true).
  { rewrite Z.even_mul.
    replace (n+1) with (Z.succ n) by lia.
    rewrite Z.even_succ. apply Z.orb_even_odd. }
  apply Z.even_spec in Heven. destruct Heven as [q Hq].
  replace (n*(n+1)) with (q*2) by lia.
  rewrite Z.div_mul by lia. ring.
Qed.
Lemma bird_normalized_concat__complete_pivots : forall p m k lb rb v,
  1 <= p <= 1000000006 -> 1 <= k <= m ->
  Zlength lb = k-1 -> Zlength rb = m-k ->
  BirdNormalizedWeight p (lb ++ v::map (fun x => x+k) rb) =
  (BirdNormalizedWeight p lb * BirdNormalizedWeight p rb * BirdPower p (v-k))
    mod 1000000007.
Proof.
  intros p m k lb rb v Hp Hk Hllen Hrlen.
  assert (Hlength : Zlength (lb ++ v::map (fun x => x+k) rb) = m).
  { assert (Hmap : Zlength (map (fun x => x+k) rb) = Zlength rb).
    { rewrite !Zlength_correct, length_map. reflexivity. }
    rewrite Zlength_app, Zlength_cons, Hmap, Hllen, Hrlen. lia. }
  assert (Hsum : ListLib.sum (lb ++ v::map (fun x => x+k) rb) =
    ListLib.sum lb + v + ListLib.sum rb + k*(m-k)).
  { rewrite ListLib.sum_app. simpl.
    rewrite bird_sum_shift__complete_pivots, Hrlen. ring. }
  pose proof (bird_triangle_double__complete_pivots m) as Htm.
  pose proof (bird_triangle_double__complete_pivots (k-1)) as Htl.
  pose proof (bird_triangle_double__complete_pivots (m-k)) as Htr.
  unfold BirdNormalizedWeight. rewrite Hlength,Hsum,Hllen,Hrlen.
  replace (ListLib.sum lb + v + ListLib.sum rb + k*(m-k) - m*(m+1)/2) with
    ((ListLib.sum lb - (k-1)*((k-1)+1)/2) +
     (ListLib.sum rb - (m-k)*((m-k)+1)/2) + (v-k)) by nia.
  destruct (bird_signed_power_laws__complete_pivots p Hp) as [Hlaw Hzero].
  rewrite <- Z.mul_mod_idemp_l by lia.
  rewrite !Hlaw. reflexivity.
Qed.
Lemma bird_fold_map__complete_pivots : forall (A B : Type) (xs : list A)
  (F : A -> B) (g : B -> Z),
  fold_right (fun y acc => g y + acc) 0 (map F xs) =
  fold_right (fun x acc => g (F x) + acc) 0 xs.
Proof.
  intros A B xs F g. induction xs; simpl; [reflexivity|rewrite IHxs; reflexivity].
Qed.
Lemma bird_sum_reindex__complete_pivots : forall (A B : Type)
  (P : A -> Prop) (Q : B -> Prop) (HP : Finite P) (HQ : Finite Q)
  (F : A -> B) (f : A -> Z) (g : B -> Z),
  (forall x, P x -> Q (F x)) ->
  (forall y, Q y -> exists x, P x /\ F x = y) ->
  (forall x y, P x -> P y -> F x = F y -> x = y) ->
  (forall x, P x -> f x = g (F x)) ->
  @Sum.sum A P HP f = @Sum.sum B Q HQ g.
Proof.
  intros A B P Q HP HQ F f g Hsound Honto Hinj Hweight.
  transitivity (fold_right (fun y acc => g y + acc) 0 (map F (@enum A P HP))).
  - unfold Sum.sum. rewrite bird_fold_map__complete_pivots.
    apply bird_fold_ext__complete_pivots. intros x Hx.
    apply Hweight. exact (proj2 (@enum_ok A P HP x) Hx).
  - symmetry. apply bird_sum_enum__complete_pivots.
    + apply Injective_map_NoDup_in; [|apply enum_nodup].
      intros x y Hx Hy Heq. apply Hinj; [| |exact Heq].
      * exact (proj2 (@enum_ok A P HP x) Hx).
      * exact (proj2 (@enum_ok A P HP y) Hy).
    + intro y. rewrite in_map_iff. split.
      * intro HQy. destruct (Honto y HQy) as [x [HPx Hxy]].
        exists x. split; [exact Hxy|exact (proj1 (@enum_ok A P HP x) HPx)].
      * intros [x [Hxy Hx]]. subst y. apply Hsound.
        exact (proj2 (@enum_ok A P HP x) Hx).
Qed.
Lemma bird_fold_app__complete_pivots : forall (A : Type) (xs ys : list A) (f : A -> Z),
  fold_right (fun x acc => f x + acc) 0 (xs ++ ys) =
  fold_right (fun x acc => f x + acc) 0 xs +
  fold_right (fun x acc => f x + acc) 0 ys.
Proof.
  intros A xs ys f. induction xs; simpl; [ring|rewrite IHxs; ring].
Qed.
Lemma bird_fold_product__complete_pivots : forall (A B : Type)
  (xs : list A) (ys : list B) (f : A -> Z) (g : B -> Z),
  fold_right (fun xy acc => f (fst xy) * g (snd xy) + acc) 0 (list_prod xs ys) =
  fold_right (fun x acc => f x + acc) 0 xs *
  fold_right (fun y acc => g y + acc) 0 ys.
Proof.
  intros A B xs ys f g. induction xs as [|x xs IH]; simpl; [ring|].
  rewrite bird_fold_app__complete_pivots, bird_fold_map__complete_pivots. simpl.
  rewrite IH.
  assert (Hfactor : fold_right (fun y acc => f x * g y + acc) 0 ys =
    f x * fold_right (fun y acc => g y + acc) 0 ys).
  { clear IH. induction ys as [|y ys IHys]; simpl; [ring|rewrite IHys; ring]. }
  rewrite Hfactor. ring.
Qed.
Lemma bird_sum_product__complete_pivots : forall (A B : Type)
  (P : A -> Prop) (Q : B -> Prop) (HP : Finite P) (HQ : Finite Q)
  (f : A -> Z) (g : B -> Z),
  @Sum.sum (A*B) (fun xy => P (fst xy) /\ Q (snd xy))
    (@Finite_prod A B P Q HP HQ) (fun xy => f (fst xy) * g (snd xy)) =
  @Sum.sum A P HP f * @Sum.sum B Q HQ g.
Proof.
  intros A B P Q HP HQ f g. unfold Sum.sum. cbn [Finite_prod enum].
  apply bird_fold_product__complete_pivots.
Qed.
Lemma bird_sum_mod__complete_pivots : forall (A : Type) (P : A -> Prop)
  (HP : Finite P) (f : A -> Z),
  @Sum.sum A P HP (fun x => f x mod 1000000007) mod 1000000007 =
  @Sum.sum A P HP f mod 1000000007.
Proof.
  intros A P HP f. unfold Sum.sum.
  generalize (@enum A P HP). intro xs. induction xs as [|x xs IH]; simpl; [reflexivity|].
  rewrite Z.add_mod_idemp_l by lia.
  rewrite <- Z.add_mod_idemp_r by lia. rewrite IH.
  rewrite Z.add_mod_idemp_r by lia. reflexivity.
Qed.
Lemma bird_empty_normalized__complete_pivots : forall p,
  BirdNormalizedWeight p (@nil Z) = 1.
Proof. intro p. unfold BirdNormalizedWeight, BirdPower. reflexivity. Qed.
Lemma bird_complete_as_sum__complete_pivots : forall p m,
  0 <= m ->
  BirdCompleteWeight p m =
  Sum.sum (fun b : list Z =>
    (Zlength b = m /\ Forall (fun x => 1 <= x < m+1) b) /\
    clos_refl_trans (list Z) (BirdErase m b) (Zrange 1 (m+1)) (@nil Z))
    (BirdNormalizedWeight p) mod 1000000007.
Proof.
  intros p m Hm. unfold BirdCompleteWeight.
  destruct (m =? 0) eqn:Hm0; [|reflexivity]. apply Z.eqb_eq in Hm0. subst m.
  assert (Hsum : Sum.sum (fun b : list Z =>
    (Zlength b = 0 /\ Forall (fun x => 1 <= x < 0+1) b) /\
    clos_refl_trans (list Z) (BirdErase 0 b) (Zrange 1 (0+1)) (@nil Z))
    (BirdNormalizedWeight p) = 1).
  { transitivity (fold_right (fun b acc => BirdNormalizedWeight p b + acc) 0 [(@nil Z)]).
    - apply bird_sum_enum__complete_pivots.
      + constructor; [simpl; tauto|constructor].
      + intro b. split.
        * intros [[Hlen _] _].
          assert (Hb : b = (@nil Z)).
          { apply length_zero_iff_nil. rewrite Zlength_correct in Hlen. lia. }
          subst b. left. reflexivity.
        * intros [Hb|Hb]; [subst b|contradiction]. split.
          -- split; [reflexivity|constructor].
          -- change (clos_refl_trans (list Z) (BirdErase 0 (@nil Z)) (@nil Z) (@nil Z)).
             apply rt_refl.
    - change (BirdNormalizedWeight p (@nil Z) + 0 = 1).
      rewrite bird_empty_normalized__complete_pivots. reflexivity. }
  rewrite Hsum. reflexivity.
Qed.
Lemma bird_endpoint_choices__complete_pivots : forall p m,
  0 <= m ->
  Sum.sum (fun v => 1 <= v < m+1) (fun v => BirdPower p (v-m)) mod 1000000007 =
  BirdLeftChoices p m.
Proof.
  intros p m Hm. unfold BirdLeftChoices. f_equal.
  eapply (bird_sum_reindex__complete_pivots Z Z
    (fun v => 1 <= v < m+1) (fun x => 0 <= x < m) _ _ (fun v => m-v)).
  - intros v Hv. lia.
  - intros x Hx. exists (m-x). split; [lia|lia].
  - intros x y Hx Hy Heq. lia.
  - intros v Hv. replace (-(m-v)) with (v-m) by lia. reflexivity.
Qed.
Lemma bird_endpoint_normalized__complete_pivots : forall p m lb v,
  1 <= p <= 1000000006 -> 1 <= m -> Zlength lb = m-1 ->
  BirdNormalizedWeight p (lb ++ [v]) =
    (BirdNormalizedWeight p lb * BirdPower p (v-m)) mod 1000000007.
Proof.
  intros p m lb v Hp Hm Hlen.
  pose proof (bird_normalized_concat__complete_pivots p m m lb (@nil Z) v
    Hp ltac:(lia) Hlen ltac:(rewrite Zlength_nil; lia)) as Hconcat.
  change (BirdNormalizedWeight p (lb ++ [v]) =
    (BirdNormalizedWeight p lb * BirdNormalizedWeight p (@nil Z) *
      BirdPower p (v-m)) mod 1000000007) in Hconcat.
  rewrite bird_empty_normalized__complete_pivots, Z.mul_1_r in Hconcat.
  exact Hconcat.
Qed.
Lemma bird_endpoint_factorization__complete_pivots : forall p m,
  1 <= p <= 1000000006 -> 1 <= m ->
  BirdPivotWeight p m m mod 1000000007 =
  (BirdCompleteWeight p (m-1) * BirdLeftChoices p m) mod 1000000007.
Proof.
  intros p m Hp Hm.
  set (DL := fun lb : list Z =>
    (Zlength lb = m-1 /\ Forall (fun x => 1 <= x < m) lb) /\
    clos_refl_trans (list Z) (BirdErase (m-1) lb) (Zrange 1 m) (@nil Z)).
  pose (HDL := (ltac:(unfold DL; typeclasses eauto) : Finite DL)).
  assert (Hbij : @Sum.sum (list Z * Z) (fun lv => DL (fst lv) /\ 1 <= snd lv < m+1)
    (@Finite_prod (list Z) Z DL (fun v => 1 <= v < m+1) HDL _)
    (fun lv => (BirdNormalizedWeight p (fst lv) * BirdPower p (snd lv-m)) mod 1000000007) =
    BirdPivotWeight p m m).
  { unfold BirdPivotWeight.
    eapply (bird_sum_reindex__complete_pivots (list Z * Z) (list Z)
      (fun lv => DL (fst lv) /\ 1 <= snd lv < m+1)
      (fun b => (Zlength b = m /\ Forall (fun x => 1 <= x < m+1) b) /\ BirdLastPivot m b m)
      _ _ (fun lv => fst lv ++ [snd lv])).
    - intros [lb v] [[[Hlen Hvalues] Hcomplete] Hv]. cbn [fst snd] in *.
      assert (Hmem : forall j, 1 <= j < m ->
        Znth (j-1) lb 0 = Znth (j-1) (lb ++ [v]) 0).
      { intros j Hj. rewrite app_Znth1 by lia. reflexivity. }
      assert (Hlast : Znth (m-1) (lb ++ [v]) 0 = v).
      { rewrite app_Znth2 by lia. replace (m-1-Zlength lb) with 0 by lia.
        apply Znth0_cons. }
      split.
      + split.
        * rewrite Zlength_app, Zlength_cons, Zlength_nil, Hlen. lia.
        * apply Forall_app. split.
          -- apply Forall_forall. intros x Hx.
             apply Forall_forall with (x:=x) in Hvalues; [lia|exact Hx].
          -- constructor; [lia|constructor].
      + apply (bird_pivot_construct_endpoint__complete_pivots m (lb ++ [v]) lb Hm Hmem Hcomplete).
        rewrite Hlast. lia.
    - intros b [[Hlen Hvalues] [Hmp [Hpath Hlast]]].
      assert (Hbne : b <> (@nil Z)).
      { intros ->. rewrite Zlength_nil in Hlen. lia. }
      destruct (@exists_last Z b Hbne) as [lb [v Hb]]. subst b.
      assert (Hllen : Zlength lb = m-1).
      { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
      assert (Hmem : forall j, 1 <= j < m ->
        Znth (j-1) lb 0 = Znth (j-1) (lb ++ [v]) 0).
      { intros j Hj. rewrite app_Znth1 by lia. reflexivity. }
      assert (Hrange : Zrange 1 (m+1) = Zrange 1 m ++ [m]).
      { rewrite (bird_Zrange_split__complete_pivots 1 m (m+1)) by lia.
        f_equal. unfold Zrange. replace (m+1-m) with 1 by lia. reflexivity. }
      assert (Hleftcanonical : clos_refl_trans (list Z) (BirdLeftErase (m-1) lb)
        (Zrange 1 m) (@nil Z)).
      { apply (bird_endpoint_closure_project__complete_pivots m (lb ++ [v]) lb
          (Zrange 1 m) Hm Hmem).
        - rewrite <- Hrange. exact Hpath.
        - apply Forall_forall. intros j Hj. apply In_Zrange in Hj. exact Hj. }
      assert (Hleftcomplete : clos_refl_trans (list Z) (BirdErase (m-1) lb)
        (Zrange 1 m) (@nil Z)).
      { apply bird_left_closure_forget__complete_pivots. exact Hleftcanonical. }
      assert (Hleftvalues : Forall (fun x => 1 <= x < m) lb).
      { pose proof (bird_complete_value_bounds__complete_pivots (m-1) lb
          ltac:(lia) Hllen ltac:(replace (m-1+1) with m by lia; exact Hleftcomplete)) as Hbounds.
        replace (m-1+1) with m in Hbounds by lia. exact Hbounds. }
      apply Forall_app in Hvalues as [Hleftold Hv].
      inversion Hv as [|? ? Hvv Hnil]; subst.
      exists (lb,v). split; [|reflexivity]. cbn [fst snd].
      split; [unfold DL; auto|exact Hvv].
    - intros [lb v] [lc w] Hlv Hcw Heq. cbn [fst snd] in Heq.
      apply app_inj_tail in Heq as [Hlc Hvw]. subst lc w. reflexivity.
    - intros [lb v] [[[Hlen Hvalues] Hcomplete] Hv]. cbn [fst snd].
      symmetry. apply bird_endpoint_normalized__complete_pivots; assumption. }
  rewrite <- Hbij. rewrite bird_sum_mod__complete_pivots.
  rewrite (bird_sum_product__complete_pivots (list Z) Z DL (fun v => 1 <= v < m+1)
    HDL _ (BirdNormalizedWeight p) (fun v => BirdPower p (v-m))).
  rewrite bird_complete_as_sum__complete_pivots by lia.
  replace (m-1+1) with m by lia.
  rewrite <- (bird_endpoint_choices__complete_pivots p m ltac:(lia)).
  rewrite <- Z.mul_mod by lia. unfold DL. reflexivity.
Qed.
Lemma bird_erasable_drop_left__complete_pivots : forall m k b left right i,
  Forall (fun j => j < k) left -> In k right -> k < i ->
  (BirdErasable m b (left ++ right) i <-> BirdErasable m b right i).
Proof.
  intros m k b left right i Hl Hkin Hki.
  assert (Hlbound : forall j, In j left -> j < k).
  { intros j Hj. apply Forall_forall with (x:=j) in Hl; assumption. }
  split.
  - intros [Hi [l [r [Hll [Hrr [Hlr [Hnear Hvalue]]]]]]].
    assert (Hlow : k <= l).
    { destruct (Z_le_dec k l); [assumption|].
      pose proof (Hnear k ltac:(apply in_or_app; right; exact Hkin) ltac:(lia)). lia. }
    split.
    + apply in_app_or in Hi as [Hi|Hi]; [specialize (Hlbound i Hi); lia|exact Hi].
    + exists l,r. split.
      * destruct Hll as [Hll|Hll]; [left; exact Hll|]. right.
        apply in_app_or in Hll as [Hll|Hll]; [specialize (Hlbound l Hll); lia|exact Hll].
      * split.
        -- destruct Hrr as [Hrr|Hrr]; [left; exact Hrr|]. right.
           apply in_app_or in Hrr as [Hrr|Hrr]; [specialize (Hlbound r Hrr); lia|exact Hrr].
        -- split; [exact Hlr|]. split; [|exact Hvalue].
           intros j Hj Hji. apply Hnear; [apply in_or_app; right; exact Hj|exact Hji].
  - intros [Hi [l [r [Hll [Hrr [Hlr [Hnear Hvalue]]]]]]].
    assert (Hlow : k <= l).
    { destruct (Z_le_dec k l); [assumption|].
      pose proof (Hnear k Hkin ltac:(lia)). lia. }
    split; [apply in_or_app; right; exact Hi|]. exists l,r. split.
    + destruct Hll as [Hll|Hll]; [left; exact Hll|right; apply in_or_app; right; exact Hll].
    + split.
      * destruct Hrr as [Hrr|Hrr]; [left; exact Hrr|right; apply in_or_app; right; exact Hrr].
      * split; [exact Hlr|]. split; [|exact Hvalue].
        intros j Hj Hji. apply in_app_or in Hj as [Hj|Hj].
        -- specialize (Hlbound j Hj). lia.
        -- apply Hnear; assumption.
Qed.
Lemma bird_right_selected_project__complete_pivots : forall r k b rb left right j,
  1 <= k -> Forall (fun i => 1 <= i < k) left ->
  Forall (fun i => 1 <= i <= r) right ->
  (forall i, 1 <= i <= r -> Znth (i+k-1) b 0 = Znth (i-1) rb 0+k) ->
  1 <= j <= r ->
  BirdErasable (r+k) b (left ++ k::map (fun i => i+k) right) (j+k) ->
  (forall i, BirdErasable (r+k) b (left ++ k::map (fun i => i+k) right) i -> j+k <= i) ->
  BirdLeftErase r rb right (remove Z.eq_dec j right).
Proof.
  intros r k b rb left right j Hk Hl Hr Hmem Hj Hfull Hleast.
  assert (Hlow : Forall (fun i => i < k) left).
  { apply Forall_forall. intros i Hi. apply Forall_forall with (x:=i) in Hl; [lia|exact Hi]. }
  assert (Hdrop : forall i, k < i ->
    (BirdErasable (r+k) b (left ++ k::map (fun i => i+k) right) i <->
     BirdErasable (r+k) b (k::map (fun i => i+k) right) i)).
  { intros i Hi. apply (bird_erasable_drop_left__complete_pivots (r+k) k b left
      (k::map (fun i => i+k) right) i); [exact Hlow|left; reflexivity|exact Hi]. }
  exists j. split.
  - apply (proj2 (bird_erasable_right_shift__complete_pivots r k b rb right j Hk Hj Hr Hmem)).
    apply (proj1 (Hdrop (j+k) ltac:(lia))). exact Hfull.
  - split; [|reflexivity]. intros i Hei.
    assert (Hi : 1 <= i <= r).
    { apply Forall_forall with (x:=i) in Hr; [exact Hr|exact (proj1 Hei)]. }
    assert (Hfulli : BirdErasable (r+k) b (left ++ k::map (fun i => i+k) right) (i+k)).
    { apply (proj2 (Hdrop (i+k) ltac:(lia))).
      apply (proj1 (bird_erasable_right_shift__complete_pivots r k b rb right i Hk Hi Hr Hmem)). exact Hei. }
    specialize (Hleast (i+k) Hfulli). lia.
Qed.
Lemma bird_left_selected_project__complete_pivots : forall r k b lb left right i,
  1 <= k -> 0 <= r -> Forall (fun j => 1 <= j < k) left ->
  Forall (fun j => 1 <= j <= r) right ->
  (forall j, 1 <= j < k -> Znth (j-1) lb 0 = Znth (j-1) b 0) ->
  1 <= i < k ->
  BirdErasable (r+k) b (left ++ k::map (fun j => j+k) right) i ->
  (forall j, BirdErasable (r+k) b (left ++ k::map (fun j => j+k) right) j -> i <= j) ->
  BirdLeftErase (k-1) lb left (remove Z.eq_dec i left).
Proof.
  intros r k b lb left right i Hk Hrn Hl Hr Hmem Hi Hei Hleast.
  assert (Hmapped : Forall (fun j => k < j <= r+k) (map (fun j => j+k) right)).
  { apply Forall_forall. intros j Hj. apply in_map_iff in Hj as [x [Hx Hin]]. subst j.
    apply Forall_forall with (x:=x) in Hr; [lia|exact Hin]. }
  exists i. split.
  - apply (proj1 (bird_erasable_left_block__complete_pivots (r+k) k b lb left
      (map (fun j => j+k) right) i ltac:(lia) Hl Hmapped Hmem Hi)). exact Hei.
  - split; [|reflexivity]. intros j Hej.
    assert (Hj : 1 <= j < k).
    { apply Forall_forall with (x:=j) in Hl; [exact Hl|exact (proj1 Hej)]. }
    apply Hleast. apply (proj2 (bird_erasable_left_block__complete_pivots (r+k) k b lb left
      (map (fun j => j+k) right) j ltac:(lia) Hl Hmapped Hmem Hj)). exact Hej.
Qed.
Lemma bird_left_remove_shape__complete_pivots : forall k left right i,
  i < k -> Forall (fun j => 1 <= j) right ->
  remove Z.eq_dec i (left ++ k::map (fun j => j+k) right) =
    remove Z.eq_dec i left ++ k::map (fun j => j+k) right.
Proof.
  intros k left right i Hi Hr. rewrite bird_remove_app__complete_pivots.
  f_equal. apply bird_remove_absent__complete_pivots.
  intros [Hin|Hin]; [lia|]. apply in_map_iff in Hin as [x [Hx Hxin]].
  apply Forall_forall with (x:=x) in Hr; [lia|exact Hxin].
Qed.
Lemma bird_right_remove_shape__complete_pivots : forall k left right j,
  1 <= j -> Forall (fun i => i < k) left ->
  remove Z.eq_dec (j+k) (left ++ k::map (fun i => i+k) right) =
    left ++ k::map (fun i => i+k) (remove Z.eq_dec j right).
Proof.
  intros k left right j Hj Hl. rewrite bird_remove_app__complete_pivots.
  rewrite (bird_remove_absent__complete_pivots left (j+k)).
  - simpl. destruct (Z.eq_dec (j+k) k); [lia|].
    rewrite bird_remove_map_shift__complete_pivots. reflexivity.
  - intro Hin. apply Forall_forall with (x:=j+k) in Hl; [lia|exact Hin].
Qed.
Lemma bird_fixed_pivot_project__complete_pivots : forall r k b lb rb left right target,
  1 <= k -> 0 <= r ->
  (forall j, 1 <= j < k -> Znth (j-1) lb 0 = Znth (j-1) b 0) ->
  (forall j, 1 <= j <= r -> Znth (j+k-1) b 0 = Znth (j-1) rb 0+k) ->
  clos_refl_trans (list Z) (BirdLeftErase (r+k) b)
    (left ++ k::map (fun j => j+k) right) target ->
  Forall (fun j => 1 <= j < k) left ->
  Forall (fun j => 1 <= j <= r) right -> In k target ->
  exists lf rf,
    target = lf ++ k::map (fun j => j+k) rf /\
    Forall (fun j => 1 <= j < k) lf /\ Forall (fun j => 1 <= j <= r) rf /\
    clos_refl_trans (list Z) (BirdLeftErase (k-1) lb) left lf /\
    clos_refl_trans (list Z) (BirdLeftErase r rb) right rf.
Proof.
  intros r k b lb rb left right target Hk Hrnonneg Hleftmem Hrightmem Hp.
  apply clos_rt_rt1n in Hp.
  remember (left ++ k::map (fun j => j+k) right) as whole eqn:Hwhole.
  revert left right Hwhole.
  induction Hp as [whole|whole next final Hedge Htail IH]; intros left right Hwhole Hl Hr Hkin.
  - exists left,right. split; [exact Hwhole|]. split; [exact Hl|].
    split; [exact Hr|]. split; apply rt_refl.
  - subst whole. destruct Hedge as [i [Hei [Hleast Hnext]]].
    assert (Hkn : In k next).
    { apply (bird_erase_closure_incl__complete_pivots (r+k) b next final
        (bird_left_closure_forget__complete_pivots (r+k) b next final
          (clos_rt1n_rt _ _ _ _ Htail))). exact Hkin. }
    assert (Hik : i <> k).
    { rewrite Hnext in Hkn. apply in_remove in Hkn as [_ Hneq]. congruence. }
    pose proof (proj1 Hei) as Hin. apply in_app_or in Hin as [Hil|Hir].
    + assert (Hi : 1 <= i < k).
      { apply Forall_forall with (x:=i) in Hl; assumption. }
      assert (Hsmall : BirdLeftErase (k-1) lb left (remove Z.eq_dec i left)).
      { eapply bird_left_selected_project__complete_pivots; eassumption. }
      assert (Hshape : next = remove Z.eq_dec i left ++ k::map (fun j => j+k) right).
      { rewrite Hnext. apply bird_left_remove_shape__complete_pivots; [lia|].
        apply Forall_forall. intros j Hj. apply Forall_forall with (x:=j) in Hr; [lia|exact Hj]. }
      assert (Hleftnext : Forall (fun j => 1 <= j < k) (remove Z.eq_dec i left)).
      { apply Forall_forall. intros j Hj. apply in_remove in Hj as [Hj _].
        apply Forall_forall with (x:=j) in Hl; assumption. }
      destruct (IH (remove Z.eq_dec i left) right Hshape Hleftnext Hr Hkin)
        as [lf [rf [Hfinal [Hlf [Hrf [Hlp Hrp]]]]]].
      exists lf,rf. split; [exact Hfinal|]. split; [exact Hlf|]. split; [exact Hrf|]. split.
      * eapply rt_trans; [apply rt_step; exact Hsmall|exact Hlp].
      * exact Hrp.
    + destruct Hir as [Hir|Hir]; [congruence|].
      apply in_map_iff in Hir as [j [Hij Hjr]]. subst i.
      assert (Hj : 1 <= j <= r).
      { apply Forall_forall with (x:=j) in Hr; assumption. }
      assert (Hsmall : BirdLeftErase r rb right (remove Z.eq_dec j right)).
      { eapply bird_right_selected_project__complete_pivots; eassumption. }
      assert (Hshape : next = left ++ k::map (fun i => i+k) (remove Z.eq_dec j right)).
      { rewrite Hnext. apply bird_right_remove_shape__complete_pivots; [lia|].
        apply Forall_forall. intros i Hi. apply Forall_forall with (x:=i) in Hl; [lia|exact Hi]. }
      assert (Hrightnext : Forall (fun i => 1 <= i <= r) (remove Z.eq_dec j right)).
      { apply bird_remove_bounds__complete_pivots. exact Hr. }
      destruct (IH left (remove Z.eq_dec j right) Hshape Hl Hrightnext Hkin)
        as [lf [rf [Hfinal [Hlf [Hrf [Hlp Hrp]]]]]].
      exists lf,rf. split; [exact Hfinal|]. split; [exact Hlf|]. split; [exact Hrf|]. split.
      * exact Hlp.
      * eapply rt_trans; [apply rt_step; exact Hsmall|exact Hrp].
Qed.
Lemma bird_initial_pivot_split__complete_pivots : forall m k,
  1 <= k <= m ->
  Zrange 1 (m+1) = Zrange 1 k ++
    k::map (fun j => j+k) (Zrange 1 (m-k+1)).
Proof.
  intros m k Hk. rewrite bird_Zrange_shift__complete_pivots.
  replace (1+k) with (k+1) by lia. replace (m-k+1+k) with (m+1) by lia.
  rewrite <- bird_Zrange_cons__complete_pivots by lia.
  apply bird_Zrange_split__complete_pivots. lia.
Qed.
Lemma bird_pivot_extract_interior__complete_pivots : forall r k b lb rb,
  1 <= k -> 1 <= r ->
  (forall j, 1 <= j < k -> Znth (j-1) lb 0 = Znth (j-1) b 0) ->
  (forall j, 1 <= j <= r -> Znth (j+k-1) b 0 = Znth (j-1) rb 0+k) ->
  1 <= Znth (k-1) b 0 -> BirdLastPivot (r+k) b k ->
  clos_refl_trans (list Z) (BirdLeftErase (k-1) lb) (Zrange 1 k) (@nil Z) /\
  exists t, BirdLastPivot r rb t /\ Znth (k-1) b 0 >= t+k.
Proof.
  intros r k b lb rb Hk Hr Hleftmem Hrightmem Hvalue [_ [Hfull Hfinal]].
  assert (Hlbound : Forall (fun j => 1 <= j < k) (Zrange 1 k)).
  { apply Forall_forall. intros j Hj. apply In_Zrange in Hj. exact Hj. }
  assert (Hrbound : Forall (fun j => 1 <= j <= r) (Zrange 1 (r+1))).
  { apply Forall_forall. intros j Hj. apply In_Zrange in Hj. lia. }
  assert (Hinit : Zrange 1 (r+k+1) = Zrange 1 k ++
    k::map (fun j => j+k) (Zrange 1 (r+1))).
  { rewrite (bird_initial_pivot_split__complete_pivots (r+k) k) by lia.
    replace (r+k-k+1) with (r+1) by lia. reflexivity. }
  assert (Hfull' : clos_refl_trans (list Z) (BirdLeftErase (r+k) b)
    (Zrange 1 k ++ k::map (fun j => j+k) (Zrange 1 (r+1))) [k]).
  { rewrite <- Hinit. exact Hfull. }
  destruct (bird_fixed_pivot_project__complete_pivots r k b lb rb
    (Zrange 1 k) (Zrange 1 (r+1)) [k] Hk ltac:(lia) Hleftmem Hrightmem
    Hfull' Hlbound Hrbound (or_introl eq_refl))
    as [lf [rf [Hend [Hlf [Hrf [Hleft Hright]]]]]].
  assert (Hlfnil : lf = (@nil Z)).
  { apply length_zero_iff_nil.
    apply (f_equal (@List.length Z)) in Hend.
    rewrite length_app in Hend. simpl in Hend. rewrite length_map in Hend. lia. }
  subst lf. split; [exact Hleft|].
  assert (Hmapped : Forall (fun j => k < j <= r+k)
    (map (fun j => j+k) (Zrange 1 (r+1)))).
  { apply Forall_forall. intros j Hj. apply in_map_iff in Hj as [x [Hx Hxin]].
    subst j. apply In_Zrange in Hxin. lia. }
  assert (Hlift : clos_refl_trans (list Z) (BirdLeftErase (r+k) b)
    (Zrange 1 (r+k+1)) (k::map (fun j => j+k) (Zrange 1 (r+1)))).
  { rewrite Hinit.
    change (clos_refl_trans (list Z) (BirdLeftErase (r+k) b)
      (Zrange 1 k ++ k::map (fun j => j+k) (Zrange 1 (r+1)))
      ((@nil Z) ++ k::map (fun j => j+k) (Zrange 1 (r+1)))).
    eapply bird_left_closure_lift__complete_pivots; try eassumption; lia. }
  assert (Hfinish : clos_refl_trans (list Z) (BirdLeftErase (r+k) b)
    (k::map (fun j => j+k) (Zrange 1 (r+1))) [k]).
  { destruct (bird_deterministic_paths_comparable__complete_pivots
      (list Z) (BirdLeftErase (r+k) b)
      (bird_left_erase_deterministic__complete_pivots (r+k) b)
      (Zrange 1 (r+k+1)) [k] (k::map (fun j => j+k) (Zrange 1 (r+1)))
      Hfull Hlift) as [Hreverse|Hforward]; [|exact Hforward].
    pose proof (bird_erase_closure_incl__complete_pivots (r+k) b [k]
      (k::map (fun j => j+k) (Zrange 1 (r+1)))
      (bird_left_closure_forget__complete_pivots _ _ _ _ Hreverse)) as Hincl.
    assert (Hin : In (1+k) [k]).
    { apply Hincl. right. apply (in_map (fun j => j+k) (Zrange 1 (r+1)) 1).
      apply In_Zrange. lia. }
    destruct Hin as [Hin|Hin]; [lia|contradiction]. }
  assert (Hne : k::map (fun j => j+k) (Zrange 1 (r+1)) <> [k]).
  { intro Heq. assert (Hin : In (1+k) (k::map (fun j => j+k) (Zrange 1 (r+1)))).
    { right. apply (in_map (fun j => j+k) (Zrange 1 (r+1)) 1). apply In_Zrange. lia. }
    rewrite Heq in Hin. destruct Hin as [Hin|Hin]; [lia|contradiction]. }
  destruct (bird_closure_last__complete_pivots (list Z) (BirdLeftErase (r+k) b)
    (k::map (fun j => j+k) (Zrange 1 (r+1))) [k] Hfinish Hne)
    as [alive [Hprefix [i [Hei [Hleast Hremove]]]]].
  assert (Hkin : In k alive).
  { assert (Hkr : In k (remove Z.eq_dec i alive)).
    { rewrite <- Hremove. left. reflexivity. }
    apply in_remove in Hkr. tauto. }
  assert (Hik : i <> k).
  { assert (Hkr : In k (remove Z.eq_dec i alive)).
    { rewrite <- Hremove. left. reflexivity. }
    apply in_remove in Hkr as [_ Hneq]. congruence. }
  destruct (bird_fixed_pivot_project__complete_pivots r k b lb rb (@nil Z)
    (Zrange 1 (r+1)) alive Hk ltac:(lia) Hleftmem Hrightmem Hprefix
    (Forall_nil _) Hrbound Hkin)
    as [al [ar [Hshape [Hal [Har [Hempty Hrightprefix]]]]]].
  assert (Halnil : al = (@nil Z)).
  { apply length_zero_iff_nil.
    pose proof (bird_left_closure_length_le__complete_pivots (k-1) lb (@nil Z) al Hempty) as Hlen.
    simpl in Hlen. lia. }
  subst al. cbn [app] in Hshape. subst alive.
  pose proof (proj1 Hei) as Hii. destruct Hii as [Hii|Hii]; [congruence|].
  apply in_map_iff in Hii as [t [Hit Htin]]. subst i.
  assert (Ht : 1 <= t <= r).
  { apply Forall_forall with (x:=t) in Har; assumption. }
  assert (Harnodup : NoDup ar).
  { assert (Hsource : NoDup (k::map (fun j => j+k) (Zrange 1 (r+1)))).
    { eapply bird_erase_closure_nodup__complete_pivots.
      - apply bird_left_closure_forget__complete_pivots. exact Hlift.
      - apply NoDup_Zrange. }
    pose proof (bird_erase_closure_nodup__complete_pivots (r+k) b
      (k::map (fun j => j+k) (Zrange 1 (r+1))) (k::map (fun j => j+k) ar)
      (bird_left_closure_forget__complete_pivots _ _ _ _ Hprefix) Hsource) as Htarget.
    inversion Htarget as [|? ? Hnot Hmapnd]; subst.
    apply NoDup_map_inv in Hmapnd. exact Hmapnd. }
  assert (Harempty : remove Z.eq_dec t ar = (@nil Z)).
  { simpl in Hremove. destruct (Z.eq_dec (t+k) k); [lia|].
    rewrite bird_remove_map_shift__complete_pivots in Hremove.
    apply (f_equal (@List.length Z)) in Hremove. simpl in Hremove.
    rewrite length_map in Hremove. apply length_zero_iff_nil. lia. }
  assert (Harsingle : ar = [t]).
  { apply (bird_remove_nil_singleton__complete_pivots ar t Harnodup Htin Harempty). }
  subst ar. exists t. split.
  - split; [exact Ht|]. split; [exact Hrightprefix|].
    assert (Hsinglebound : Forall (fun j => 1 <= j <= r) [t]).
    { constructor; [exact Ht|constructor]. }
    apply (proj2 (bird_erasable_right_shift__complete_pivots r k b rb [t] t Hk Ht
      Hsinglebound Hrightmem)). exact Hei.
  - destruct (Z_le_dec (t+k) (Znth (k-1) b 0)); [lia|].
    assert (Hpivot : BirdErasable (r+k) b [k;t+k] k).
    { split; [left; reflexivity|]. exists 0,(t+k).
      split; [left; reflexivity|]. split; [right; right; left; reflexivity|].
      split; [lia|]. split.
      - intros j [Hj|[Hj|Hj]] Hji; [congruence|lia|contradiction].
      - lia. }
    change (BirdErasable (r+k) b [k;t+k] k) in Hpivot.
    specialize (Hleast k Hpivot). lia.
Qed.
Lemma bird_Zlength_map_shift__complete_pivots : forall (b : list Z) k,
  Zlength (map (fun x => x+k) b) = Zlength b.
Proof. intros b k. rewrite !Zlength_correct, length_map. reflexivity. Qed.
Lemma bird_Znth_map_shift__complete_pivots : forall (b : list Z) k i,
  0 <= i < Zlength b ->
  Znth i (map (fun x => x+k) b) 0 = Znth i b 0+k.
Proof.
  intros b k i Hi. unfold Znth.
  rewrite (map_nth_len Z Z (fun x => x+k) b (Z.to_nat i) 0 0).
  - reflexivity.
  - rewrite Zlength_correct in Hi. lia.
Qed.
Lemma bird_map_shift_inverse__complete_pivots : forall (b : list Z) k,
  map (fun x => x+k) (map (fun x => x-k) b) = b.
Proof.
  induction b as [|x xs IH]; intro k; simpl; [reflexivity|].
  rewrite IH. f_equal. lia.
Qed.
Lemma bird_list_split__complete_pivots : forall (b : list Z) pos,
  0 <= pos < Zlength b ->
  exists lb v rb, b = lb ++ v::rb /\ Zlength lb = pos /\
    Zlength rb = Zlength b-pos-1.
Proof.
  intros b pos Hp.
  destruct (nth_error b (Z.to_nat pos)) as [v|] eqn:Hnth.
  - apply nth_error_split in Hnth as [lb [rb [Hb Hlen]]].
    exists lb,v,rb. split; [exact Hb|]. split.
    + rewrite Zlength_correct,Hlen. lia.
    + rewrite Hb,Zlength_app,Zlength_cons.
      assert (Hleft : Zlength lb = pos).
      { rewrite Zlength_correct,Hlen. lia. }
      rewrite Hleft. lia.
  - apply nth_error_None in Hnth. rewrite Zlength_correct in Hp. lia.
Qed.
Lemma bird_concat_memories__complete_pivots : forall r k lb rb v,
  1 <= k -> 0 <= r -> Zlength lb = k-1 -> Zlength rb = r ->
  (forall j, 1 <= j < k ->
    Znth (j-1) lb 0 = Znth (j-1) (lb ++ v::map (fun x => x+k) rb) 0) /\
  (forall j, 1 <= j <= r ->
    Znth (j+k-1) (lb ++ v::map (fun x => x+k) rb) 0 = Znth (j-1) rb 0+k) /\
  Znth (k-1) (lb ++ v::map (fun x => x+k) rb) 0 = v.
Proof.
  intros r k lb rb v Hk Hr Hllen Hrlen. split.
  - intros j Hj. rewrite app_Znth1 by lia. reflexivity.
  - split.
    + intros j Hj. rewrite app_Znth2 by lia.
      replace (j+k-1-Zlength lb) with j by lia.
      rewrite Znth_cons by lia. apply bird_Znth_map_shift__complete_pivots. lia.
    + rewrite app_Znth2 by lia.
      replace (k-1-Zlength lb) with 0 by lia. apply Znth0_cons.
Qed.
Lemma bird_right_joint_weight__complete_pivots : forall p r,
  @Sum.sum (list Z * Z) (fun rs =>
    ((Zlength (fst rs) = r /\ Forall (fun x => 1 <= x < r+1) (fst rs)) /\
      1 <= snd rs < r+1) /\
    exists t, BirdLastPivot r (fst rs) t /\ t <= snd rs)
    (@Finite_subset (list Z * Z)
      (fun rs => (Zlength (fst rs) = r /\ Forall (fun x => 1 <= x < r+1) (fst rs)) /\
        1 <= snd rs < r+1)
      (fun rs => exists t, BirdLastPivot r (fst rs) t /\ t <= snd rs)
      (@Finite_prod (list Z) Z
        (fun rb => Zlength rb = r /\ Forall (fun x => 1 <= x < r+1) rb)
        (fun s => 1 <= s < r+1) _ _))
    (fun rs => BirdNormalizedWeight p (fst rs) * BirdPower p (snd rs))
    mod 1000000007 = BirdWeightedPartial p r (r+1).
Proof.
  intros p r. unfold BirdWeightedPartial. f_equal.
  etransitivity.
  - apply (bird_finite_partition_sum__complete_pivots (list Z * Z) Z
      (fun rs => (Zlength (fst rs) = r /\ Forall (fun x => 1 <= x < r+1) (fst rs)) /\
        1 <= snd rs < r+1)
      (fun t => 1 <= t < r+1)
      (fun rs => exists t, BirdLastPivot r (fst rs) t /\ t <= snd rs)
      (fun rs t => BirdLastPivot r (fst rs) t /\ t <= snd rs)).
    + intros rs Hbase. split.
      * intros [t [Htp Hts]]. exists t. split.
        -- split; [destruct Htp as [Ht _]; lia|auto].
        -- intros z [_ [Hzp Hzs]].
           eapply bird_last_pivot_unique__complete_pivots; eassumption.
      * intros [t [[Ht [Htp Hts]] Hu]]. exists t. auto.
    + intros rs t Hbase Ht [Htp Hts]. exists t. auto.
  - apply sum_ext. intros t Ht.
    transitivity (@Sum.sum (list Z * Z) (fun rs =>
      ((Zlength (fst rs) = r /\ Forall (fun x => 1 <= x < r+1) (fst rs)) /\
        BirdLastPivot r (fst rs) t) /\ t <= snd rs < r+1)
      (@Finite_prod (list Z) Z
        (fun rb => (Zlength rb = r /\ Forall (fun x => 1 <= x < r+1) rb) /\
          BirdLastPivot r rb t)
        (fun s => t <= s < r+1) _ _)
      (fun rs => BirdNormalizedWeight p (fst rs) * BirdPower p (snd rs))).
    + eapply (bird_sum_reindex__complete_pivots (list Z * Z) (list Z * Z)
        (fun rs => ((Zlength (fst rs) = r /\ Forall (fun x => 1 <= x < r+1) (fst rs)) /\
          1 <= snd rs < r+1) /\ (BirdLastPivot r (fst rs) t /\ t <= snd rs))
        (fun rs => ((Zlength (fst rs) = r /\ Forall (fun x => 1 <= x < r+1) (fst rs)) /\
          BirdLastPivot r (fst rs) t) /\ t <= snd rs < r+1)
        _ _ (fun rs => rs)).
      * intros [rb s] [[[Hlen Hvalues] Hs] [Htp Hts]]. cbn [fst snd] in *.
        split.
        -- split; [split; assumption|exact Htp].
        -- lia.
      * intros [rb s] [[[Hlen Hvalues] Htp] Hs]. cbn [fst snd] in *.
        exists (rb,s). split; [|reflexivity]. cbn [fst snd].
        split.
        -- split; [split; assumption|lia].
        -- split; [exact Htp|lia].
      * intros x y Hx Hy Heq. exact Heq.
      * intros rs Hrs. reflexivity.
    + unfold BirdPivotWeight, BirdChoiceWeight.
      apply (bird_sum_product__complete_pivots (list Z) Z
        (fun rb => (Zlength rb = r /\ Forall (fun x => 1 <= x < r+1) rb) /\
          BirdLastPivot r rb t)
        (fun s => t <= s < r+1) _ _ (BirdNormalizedWeight p) (BirdPower p)).
Qed.
Lemma bird_app_split_injective__complete_pivots : forall (left other tail rest : list Z),
  List.length left = List.length other -> left ++ tail = other ++ rest ->
  left = other /\ tail = rest.
Proof.
  induction left as [|x xs IH]; intros [|y ys] tail rest Hlen Heq; simpl in *; try discriminate.
  - auto.
  - injection Heq as Hxy Htail. subst y.
    destruct (IH ys tail rest ltac:(lia) Htail) as [Hxs Hrest]. subst ys. auto.
Qed.
Lemma bird_shift_map_injective__complete_pivots : forall (left right : list Z) k,
  map (fun x => x+k) left = map (fun x => x+k) right -> left = right.
Proof.
  induction left as [|x xs IH]; intros [|y ys] k Heq; simpl in Heq; try discriminate.
  - reflexivity.
  - injection Heq as Hxy Htail. assert (x=y) by lia. subst y.
    f_equal. apply (IH ys k Htail).
Qed.
Lemma bird_interior_factorization__complete_pivots : forall p m k,
  1 <= p <= 1000000006 -> 1 <= k < m ->
  BirdPivotWeight p m k mod 1000000007 =
  (BirdCompleteWeight p (k-1) * BirdWeightedPartial p (m-k) (m-k+1)) mod 1000000007.
Proof.
  intros p m k Hp Hk.
  set (r := m-k).
  assert (Hr : 1 <= r) by (unfold r; lia).
  set (DL := fun lb : list Z =>
    (Zlength lb = k-1 /\ Forall (fun x => 1 <= x < k) lb) /\
    clos_refl_trans (list Z) (BirdErase (k-1) lb) (Zrange 1 k) (@nil Z)).
  set (DJ := fun rs : list Z * Z =>
    ((Zlength (fst rs) = r /\ Forall (fun x => 1 <= x < r+1) (fst rs)) /\
      1 <= snd rs < r+1) /\
    exists t, BirdLastPivot r (fst rs) t /\ t <= snd rs).
  pose (HDL := (ltac:(unfold DL; typeclasses eauto) : Finite DL)).
  pose (HDJ := (@Finite_subset (list Z * Z)
    (fun rs => (Zlength (fst rs) = r /\ Forall (fun x => 1 <= x < r+1) (fst rs)) /\
      1 <= snd rs < r+1)
    (fun rs => exists t, BirdLastPivot r (fst rs) t /\ t <= snd rs)
    (@Finite_prod (list Z) Z
      (fun rb => Zlength rb = r /\ Forall (fun x => 1 <= x < r+1) rb)
      (fun s => 1 <= s < r+1) _ _))).
  assert (Hbij : @Sum.sum (list Z * (list Z * Z)) (fun lr => DL (fst lr) /\ DJ (snd lr))
    (@Finite_prod (list Z) (list Z * Z) DL DJ HDL HDJ)
    (fun lr => (BirdNormalizedWeight p (fst lr) *
      (BirdNormalizedWeight p (fst (snd lr)) * BirdPower p (snd (snd lr)))) mod 1000000007) =
    BirdPivotWeight p m k).
  { unfold BirdPivotWeight.
    eapply (bird_sum_reindex__complete_pivots (list Z * (list Z * Z)) (list Z)
      (fun lr => DL (fst lr) /\ DJ (snd lr))
      (fun b => (Zlength b = m /\ Forall (fun x => 1 <= x < m+1) b) /\ BirdLastPivot m b k)
      _ _ (fun lr => fst lr ++ (snd (snd lr)+k)::map (fun x => x+k) (fst (snd lr)))).
    - intros [lb [rb s]] [[[Hllen Hlvalues] Hleftcomplete]
        [[[Hrlen Hrvalues] Hs] [t [Htp Hts]]]]. cbn [fst snd] in *.
      destruct (bird_concat_memories__complete_pivots r k lb rb (s+k)
        ltac:(lia) ltac:(lia) Hllen Hrlen) as [Hleftmem [Hrightmem Hlast]].
      split.
      + split.
        * rewrite Zlength_app,Zlength_cons,bird_Zlength_map_shift__complete_pivots,Hllen,Hrlen.
          unfold r. lia.
        * apply Forall_app. split.
          -- apply Forall_forall. intros x Hx.
             apply Forall_forall with (x:=x) in Hlvalues; [lia|exact Hx].
          -- constructor; [unfold r in Hs; lia|].
             apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [y [Hy Hyin]]. subst x.
             apply Forall_forall with (x:=y) in Hrvalues; [unfold r in Hrvalues; lia|exact Hyin].
      + apply (bird_pivot_construct_interior__complete_pivots m k
          (lb ++ (s+k)::map (fun x => x+k) rb) lb rb t Hk Hleftmem).
        * unfold r in Hrightmem. exact Hrightmem.
        * exact Hleftcomplete.
        * unfold r in Htp. exact Htp.
        * rewrite Hlast. unfold r in Hs. lia.
        * rewrite Hlast. lia.
    - intros b [[Hlen Hvalues] Hlastpivot].
      destruct (bird_list_split__complete_pivots b (k-1) ltac:(lia))
        as [lb [v [raw [Hb [Hllen Hrawlen]]]]].
      set (rb := map (fun x => x-k) raw).
      assert (Hrlen : Zlength rb = r).
      { unfold rb. change (Zlength (map (fun x => x+(-k)) raw) = r).
        rewrite bird_Zlength_map_shift__complete_pivots,Hrawlen,Hlen. unfold r. lia. }
      assert (Hrepr : b = lb ++ v::map (fun x => x+k) rb).
      { rewrite Hb. unfold rb. rewrite bird_map_shift_inverse__complete_pivots. reflexivity. }
      destruct (bird_concat_memories__complete_pivots r k lb rb v ltac:(lia) ltac:(lia)
        Hllen Hrlen) as [Hleftmem [Hrightmem Hlast]].
      rewrite <- Hrepr in Hleftmem,Hrightmem,Hlast.
      pose proof (Forall_Znth_Zlength (fun x => 1 <= x < m+1) b 0 (k-1)
        Hvalues ltac:(lia)) as Hv. rewrite Hlast in Hv.
      assert (Hlast' : BirdLastPivot (r+k) b k).
      { replace (r+k) with m by (unfold r; lia). exact Hlastpivot. }
      destruct (bird_pivot_extract_interior__complete_pivots r k b lb rb ltac:(lia) Hr
        Hleftmem Hrightmem ltac:(rewrite Hlast; lia) Hlast')
        as [Hleftcanonical [t [Hrightpivot Hthreshold]]].
      assert (Hleftcomplete : clos_refl_trans (list Z) (BirdErase (k-1) lb)
        (Zrange 1 k) (@nil Z)).
      { apply bird_left_closure_forget__complete_pivots. exact Hleftcanonical. }
      assert (Hlvalues : Forall (fun x => 1 <= x < k) lb).
      { pose proof (bird_complete_value_bounds__complete_pivots (k-1) lb
          ltac:(lia) Hllen ltac:(replace (k-1+1) with k by lia; exact Hleftcomplete)) as Hbounds.
        replace (k-1+1) with k in Hbounds by lia. exact Hbounds. }
      assert (Hrvalues : Forall (fun x => 1 <= x < r+1) rb).
      { apply bird_complete_value_bounds__complete_pivots; [lia|exact Hrlen|].
        apply (bird_last_pivot_complete__complete_pivots r rb t Hrightpivot). }
      exists (lb,(rb,v-k)). split.
      + cbn [fst snd]. split.
        * unfold DL. auto.
        * unfold DJ. cbn [fst snd]. split.
          -- split; [auto|]. destruct Hrightpivot as [Ht _].
             rewrite Hlast in Hthreshold. unfold r. lia.
          -- exists t. split; [exact Hrightpivot|]. rewrite Hlast in Hthreshold. lia.
      + cbn [fst snd]. replace (v-k+k) with v by lia. symmetry. exact Hrepr.
    - intros [lb [rb s]] [lc [rc t]] Hsource Hother Heq. cbn [fst snd] in *.
      destruct Hsource as [[[Hllen Hlvalues] Hlp] Hrs].
      destruct Hother as [[[Hclen Hcvalues] Hcp] Hrt].
      destruct (bird_app_split_injective__complete_pivots lb lc
        ((s+k)::map (fun x => x+k) rb) ((t+k)::map (fun x => x+k) rc)
        ltac:(rewrite Zlength_correct in Hllen,Hclen; lia) Heq) as [Hlc Htails].
      injection Htails as Hst Hmaps. assert (s=t) by lia.
      apply bird_shift_map_injective__complete_pivots in Hmaps. subst lc rc t. reflexivity.
    - intros [lb [rb s]] [[[Hllen Hlvalues] Hlp] [[[Hrlen Hrvalues] Hs] Hpivot]].
      cbn [fst snd] in *.
      pose proof (bird_normalized_concat__complete_pivots p m k lb rb (s+k)
        Hp ltac:(lia) Hllen ltac:(unfold r in Hrlen; exact Hrlen)) as Hnorm.
      rewrite Hnorm. replace (s+k-k) with s by lia.
      f_equal. ring. }
  rewrite <- Hbij. rewrite bird_sum_mod__complete_pivots.
  rewrite (bird_sum_product__complete_pivots (list Z) (list Z * Z) DL DJ
    HDL HDJ (BirdNormalizedWeight p)
    (fun rs => BirdNormalizedWeight p (fst rs) * BirdPower p (snd rs))).
  rewrite bird_complete_as_sum__complete_pivots by lia.
  replace (k-1+1) with k by lia.
  fold r. rewrite <- (bird_right_joint_weight__complete_pivots p r).
  rewrite <- Z.mul_mod by lia. unfold DL,DJ. reflexivity.
Qed.
Lemma bird_pivot_factorization__complete_pivots : forall p m k,
  1 <= p <= 1000000006 -> 1 <= k <= m ->
  BirdPivotWeight p m k mod 1000000007 =
  (BirdCompleteWeight p (k-1) *
    (if k =? m then BirdLeftChoices p m else BirdWeightedPartial p (m-k) (m-k+1)))
    mod 1000000007.
Proof.
  intros p m k Hp Hk. destruct (k =? m) eqn:Hkm.
  - apply Z.eqb_eq in Hkm. subst k.
    apply bird_endpoint_factorization__complete_pivots; [exact Hp|lia].
  - apply Z.eqb_neq in Hkm.
    apply bird_interior_factorization__complete_pivots; [exact Hp|lia].
Qed.
Lemma bird_table_ranges__complete_pivots : forall p n row pivot fs gs j,
  BirdCompleteTable p n row pivot fs gs -> 0 <= j <= n+1 ->
  0 <= Znth j fs 0 < 1000000007 /\ 0 <= Znth j gs 0 < 1000000007.
Proof.
  intros p n row pivot fs gs j [_ [_ [_ [_ [_ Hranges]]]]] Hj.
  apply Hranges. exact Hj.
Qed.
Lemma bird_table_completed__complete_pivots : forall p n row pivot fs gs j,
  BirdCompleteTable p n row pivot fs gs -> 0 <= j < row ->
  Znth j fs 0 = BirdCompleteWeight p j /\
  Znth j gs 0 = BirdWeightedPartial p j (j+1).
Proof.
  intros p n row pivot fs gs j [Hf0 [Hg0 [Hprefix Hrest]]] Hj.
  destruct (Z.eq_dec j 0) as [->|Hj0].
  - split.
    + rewrite Hf0. unfold BirdCompleteWeight. reflexivity.
    + rewrite Hg0. destruct (bird_partial_empty__complete_pivots p 0) as [Hfp Hgp].
      exact (eq_sym Hgp).
  - apply Hprefix. lia.
Qed.
Lemma bird_choices_from_powers__complete_pivots : forall p n ps ips sums row k,
  BirdPowers p (n+1) ps ips sums -> 1 <= k <= row -> row <= n ->
  let choices := Z.rem (Znth row sums 0 - Znth (k-1) sums 0 + 1000000007) 1000000007 in
  0 <= choices < 1000000007 /\
  choices mod 1000000007 = BirdChoiceWeight p k (row+1) mod 1000000007.
Proof.
  intros p n ps ips sums row k Hp Hk Hrow choices.
  destruct (Hp row ltac:(lia)) as [Hpsr [Hipsr [Hsumr [Hpr [Hipr Hsr]]]]].
  destruct (Hp (k-1) ltac:(lia)) as [Hpsk [Hipsk [Hsumk [Hpk [Hipk Hsk]]]]].
  unfold choices. rewrite Z.rem_mod_nonneg by lia. split.
  - apply Z.mod_pos_bound. lia.
  - rewrite Z.mod_mod by discriminate.
    rewrite Hsumr,Hsumk. replace (k-1+1) with k by lia.
    symmetry. apply bird_choice_interval_difference__complete_pivots. exact Hk.
Qed.
Lemma bird_complete_table_c_step__complete_pivots : forall p n row k fs gs factor choices,
  1 <= k <= row -> row <= n -> Zlength fs = n+2 -> Zlength gs = n+2 ->
  BirdCompleteTable p n row k fs gs -> 0 <= factor -> 0 <= choices ->
  factor mod 1000000007 = BirdPivotWeight p row k mod 1000000007 ->
  choices mod 1000000007 = BirdChoiceWeight p k (row+1) mod 1000000007 ->
  BirdCompleteTable p n row (k+1)
    (replace_Znth row (Z.rem (Znth row fs 0 + Z.rem factor 1000000007) 1000000007) fs)
    (replace_Znth row (Z.rem (Znth row gs 0 + Z.rem factor 1000000007 * choices) 1000000007) gs).
Proof.
  intros p n row k fs gs factor choices Hk Hrow Hflen Hglen Htable
    Hfactor_nonneg Hchoices_nonneg Hfactor Hchoices.
  destruct (bird_table_ranges__complete_pivots p n row k fs gs row Htable ltac:(lia))
    as [Hfr Hgr].
  pose proof (Z.rem_bound_pos factor 1000000007 Hfactor_nonneg ltac:(lia)) as Hrem.
  rewrite (Z.rem_mod_nonneg (Znth row fs 0 + Z.rem factor 1000000007) 1000000007)
    by lia.
  rewrite (Z.rem_mod_nonneg (Znth row gs 0 + Z.rem factor 1000000007 * choices) 1000000007)
    by nia.
  rewrite (Z.rem_mod_nonneg factor 1000000007 Hfactor_nonneg ltac:(lia)).
  assert (Hf : (Znth row fs 0 + factor mod 1000000007) mod 1000000007 =
    (Znth row fs 0 + BirdPivotWeight p row k) mod 1000000007).
  { rewrite <- (Z.add_mod_idemp_r (Znth row fs 0) (BirdPivotWeight p row k) 1000000007)
      by discriminate. rewrite Hfactor. reflexivity. }
  assert (Hprod : ((factor mod 1000000007) * choices) mod 1000000007 =
    (BirdPivotWeight p row k * BirdChoiceWeight p k (row+1)) mod 1000000007).
  { rewrite (Z.mul_mod (factor mod 1000000007) choices 1000000007) by discriminate.
    rewrite Z.mod_mod by discriminate. rewrite Hfactor,Hchoices.
    rewrite <- Z.mul_mod by discriminate. reflexivity. }
  assert (Hg : (Znth row gs 0 + (factor mod 1000000007) * choices) mod 1000000007 =
    (Znth row gs 0 + BirdPivotWeight p row k * BirdChoiceWeight p k (row+1)) mod 1000000007).
  { rewrite <- (Z.add_mod_idemp_r (Znth row gs 0) ((factor mod 1000000007)*choices) 1000000007)
      by discriminate. rewrite Hprod. rewrite Z.add_mod_idemp_r by discriminate. reflexivity. }
  rewrite Hf,Hg. apply bird_complete_table_pivot_step__complete_pivots; assumption.
Qed.
Lemma bird_mod_trial__wall_completion :
  forall d, 2 <= d <= 31623 -> 1000000007 mod d <> 0.
Proof.
  assert (Htrial : forallb
    (fun k => negb (Z.eqb (1000000007 mod k) 0))
    (Zrange 2 31624) = true) by (vm_compute; reflexivity).
  intros d Hd.
  apply forallb_forall with (x := d) in Htrial.
  - apply Bool.negb_true_iff in Htrial.
    now apply Z.eqb_neq in Htrial.
  - apply In_Zrange. lia.
Qed.
Lemma bird_mod_prime__wall_completion : prime 1000000007.
Proof.
  apply (proj1 (prime_alt 1000000007)).
  split; [lia|].
  intros d Hd Hdiv.
  destruct Hdiv as [q Hq].
  assert (Hqpos : 1 < q) by nia.
  destruct (Z_le_gt_dec d 31623) as [Hsmall|Hlarge].
  - apply (bird_mod_trial__wall_completion d ltac:(lia)).
    rewrite Hq. apply Z.mod_mul. lia.
  - assert (Hqsmall : q <= 31623) by nia.
    apply (bird_mod_trial__wall_completion q ltac:(lia)).
    rewrite Hq, Z.mul_comm. apply Z.mod_mul. lia.
Qed.
Lemma bird_erasable_persist__wall_completion :
  forall m b alive x y,
    BirdErasable m b alive x -> BirdErasable m b alive y ->
    x <> y -> BirdErasable m b (remove Z.eq_dec y alive) x.
Proof.
  intros m b alive x y
    [Hx [l [r [Hl [Hr [Hlr [Hgap Hmem]]]]]]]
    [Hy [u [v [Hu [Hv [Huv [Hgap' Hmem']]]]]]] Hneq.
  split.
  { apply in_in_remove; assumption. }
  destruct (Z.eq_dec y l) as [Eyl|Eyl].
  - subst l. exists u, r.
    split.
    { destruct Hu as [->|Hu]; [now left|right].
      apply in_in_remove; [lia|exact Hu]. }
    split.
    { destruct Hr as [->|Hr]; [now left|right].
      apply in_in_remove; [lia|exact Hr]. }
    split; [lia|]. split; [|lia].
    intros z Hz Hzrange.
    apply in_remove in Hz as [Hz Hzy].
    destruct (Z_lt_ge_dec z y) as [Hzylt|Hzyge].
    + pose proof (Hgap' z Hz ltac:(lia)); lia.
    + apply Hgap; [exact Hz|lia].
  - destruct (Z.eq_dec y r) as [Eyr|Eyr].
    + subst r. exists l, v.
      split.
      { destruct Hl as [->|Hl]; [now left|right].
        apply in_in_remove; [lia|exact Hl]. }
      split.
      { destruct Hv as [->|Hv]; [now left|right].
        apply in_in_remove; [lia|exact Hv]. }
      split; [lia|]. split; [|lia].
      intros z Hz Hzrange.
      apply in_remove in Hz as [Hz Hzy].
      destruct (Z_lt_ge_dec z y) as [Hzylt|Hzyge].
      * apply Hgap; [exact Hz|lia].
      * pose proof (Hgap' z Hz ltac:(lia)); lia.
    + exists l, r.
      split.
      { destruct Hl as [->|Hl]; [now left|right].
        apply in_in_remove; [lia|exact Hl]. }
      split.
      { destruct Hr as [->|Hr]; [now left|right].
        apply in_in_remove; [lia|exact Hr]. }
      split; [exact Hlr|]. split; [|exact Hmem].
      intros z Hz Hzrange. apply in_remove in Hz as [Hz _].
      now apply Hgap.
Qed.
Lemma bird_erase_diamond__wall_completion :
  forall m b alive s t,
    BirdErase m b alive s -> BirdErase m b alive t ->
    exists u,
      (s = u \/ BirdErase m b s u) /\
      (t = u \/ BirdErase m b t u).
Proof.
  intros m b alive s t [x [Hx ->]] [y [Hy ->]].
  destruct (Z.eq_dec x y) as [->|Hxy].
  - exists (remove Z.eq_dec y alive). split; now left.
  - exists (remove Z.eq_dec y (remove Z.eq_dec x alive)).
    split; right.
    + exists y. split.
      * eapply bird_erasable_persist__wall_completion; eauto.
      * reflexivity.
    + exists x. split.
      * eapply bird_erasable_persist__wall_completion; eauto.
      * apply remove_remove_comm.
Qed.
Lemma bird_erase_strip__wall_completion :
  forall m b alive t,
    clos_refl_trans (list Z) (BirdErase m b) alive t ->
    forall s, (alive = s \/ BirdErase m b alive s) ->
    exists u, (t = u \/ BirdErase m b t u) /\
      clos_refl_trans (list Z) (BirdErase m b) s u.
Proof.
  intros m b alive t Hrun.
  induction Hrun as [x y Hxy|x|x y z Hxy IHxy Hyz IHyz]; intros s Hs.
  - destruct Hs as [<-|Hxs].
    + exists y. split; [now left|now apply rt_step].
    + destruct (bird_erase_diamond__wall_completion m b x y s Hxy Hxs)
        as [u [Hyu Hsu]].
      exists u. split; [exact Hyu|].
      destruct Hsu as [<-|Hsu]; [apply rt_refl|now apply rt_step].
  - exists s. split; [exact Hs|apply rt_refl].
  - destruct (IHxy s Hs) as [v [Hyv Hsv]].
    destruct (IHyz v Hyv) as [u [Hzu Hvu]].
    exists u. split; [exact Hzu|].
    eapply rt_trans; eassumption.
Qed.
Lemma bird_erase_confluent__wall_completion :
  forall m b alive s t,
    clos_refl_trans (list Z) (BirdErase m b) alive s ->
    clos_refl_trans (list Z) (BirdErase m b) alive t ->
    exists u,
      clos_refl_trans (list Z) (BirdErase m b) s u /\
      clos_refl_trans (list Z) (BirdErase m b) t u.
Proof.
  intros m b alive s t Hs Ht. revert s Hs.
  induction Ht as [x y Hxy|x|x y z Hxy IHxy Hyz IHyz]; intros s Hs.
  - destruct (bird_erase_strip__wall_completion m b x s Hs y (or_intror Hxy))
      as [u [Hsu Hyu]].
    exists u. split; [|exact Hyu].
    destruct Hsu as [<-|Hsu]; [apply rt_refl|now apply rt_step].
  - exists s. split; [apply rt_refl|exact Hs].
  - destruct (IHxy s Hs) as [v [Hsv Hyv]].
    destruct (IHyz v Hyv) as [u [Hvu Hzu]].
    exists u. split; [|exact Hzu].
    eapply rt_trans; eassumption.
Qed.
Lemma bird_terminal_run_eq__wall_completion :
  forall m b alive t,
    clos_refl_trans (list Z) (BirdErase m b) alive t ->
    (forall x, ~ BirdErasable m b alive x) -> alive = t.
Proof.
  intros m b alive t Hrun.
  induction Hrun as [x y [i [Hi _]]|x|x y z Hxy IHxy Hyz IHyz]; intros Hterm.
  - exfalso. exact (Hterm i Hi).
  - reflexivity.
  - specialize (IHxy Hterm). subst y. now apply IHyz.
Qed.
Lemma bird_terminal_unique__wall_completion :
  forall m b alive s t,
    clos_refl_trans (list Z) (BirdErase m b) alive s ->
    clos_refl_trans (list Z) (BirdErase m b) alive t ->
    (forall x, ~ BirdErasable m b s x) ->
    (forall x, ~ BirdErasable m b t x) -> s = t.
Proof.
  intros m b alive s t Hs Ht Hterms Htermt.
  destruct (bird_erase_confluent__wall_completion m b alive s t Hs Ht)
    as [u [Hsu Htu]].
  pose proof (bird_terminal_run_eq__wall_completion m b s u Hsu Hterms).
  pose proof (bird_terminal_run_eq__wall_completion m b t u Htu Htermt).
  congruence.
Qed.
Lemma prime_product_not_divisible__wall_completion :
  forall p l,
    prime p ->
    Forall (fun x => 1 <= x < p) l ->
    ~ (p | fold_right Z.mul 1 l).
Proof.
  intros p l Hp Hall.
  induction Hall as [|x l Hx Hall IH]; simpl.
  - intros [q Hq].
    pose proof (prime_ge_2 p Hp).
    destruct (Z_le_gt_dec q 0); nia.
  - intros Hdiv.
    apply prime_mult in Hdiv; [|exact Hp].
    destruct Hdiv as [Hxdiv|Hrest].
    + destruct Hxdiv as [q Hq].
      pose proof (prime_ge_2 p Hp).
      destruct (Z_le_gt_dec q 0); nia.
    + exact (IH Hrest).
Qed.
Lemma NoDup_map_Zof_nat_seq__wall_completion :
  forall start len,
    NoDup (map Z.of_nat (seq start len)).
Proof.
  intros.
  apply NoDup_map_NoDup_ForallPairs.
  - unfold ForallPairs. intros a b _ _ Heq.
    now apply Nat2Z.inj in Heq.
  - apply seq_NoDup.
Qed.
Lemma in_lucas_residues__wall_completion :
  forall p x,
    1 < p ->
    In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) <->
    1 <= x < p.
Proof.
  intros p x Hp.
  rewrite in_map_iff.
  split.
  - intros [n [Hx Hin]].
    subst x.
    apply in_seq in Hin.
    zify; lia.
  - intros Hx.
    exists (Z.to_nat x).
    split.
    + rewrite Z2Nat.id by lia. reflexivity.
    + apply in_seq. zify; lia.
Qed.
Lemma prime_mul_mod_cancel__wall_completion :
  forall p a x y,
    prime p -> 0 < a < p -> 1 <= x < p -> 1 <= y < p ->
    (a * x) mod p = (a * y) mod p -> x = y.
Proof.
  intros p a x y Hp Ha Hx Hy Heq.
  pose proof (prime_ge_2 p Hp) as Hp2.
  assert (Hdiv : (p | a * (x - y))).
  { apply Zmod_divide; [lia|].
    replace (a * (x - y)) with (a * x - a * y) by ring.
    rewrite Zminus_mod, Heq, Z.sub_diag.
    apply Z.mod_0_l; lia. }
  assert (Hrel : rel_prime p a).
  { apply rel_prime_sym.
    destruct Hp as [Hpgt Hall].
    apply Hall; lia. }
  pose proof (Gauss p a (x - y) Hdiv Hrel) as Hdivxy.
  destruct Hdivxy as [k Hk].
  assert (-p < x - y < p) by lia.
  subst.
  assert (-1 < k) by (apply (Zmult_lt_reg_r (-1) k p); lia).
  assert (k < 1) by (apply (Zmult_lt_reg_r k 1 p); lia).
  lia.
Qed.
Lemma prime_mul_residue_in_lucas_residues__wall_completion :
  forall p a x,
    prime p -> 0 < a < p ->
    In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) ->
    In ((a * x) mod p)
      (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
  intros p a x Hp Ha Hx.
  pose proof (prime_ge_2 p Hp) as Hp2.
  apply in_lucas_residues__wall_completion; [lia|].
  apply in_lucas_residues__wall_completion in Hx; [|lia].
  split.
  - assert (Hrel_pa : rel_prime p a).
    { apply rel_prime_sym.
      destruct Hp as [Hpgt Hall]. apply Hall; lia. }
    assert (Hrel_px : rel_prime p x).
    { apply rel_prime_sym.
      destruct Hp as [Hpgt Hall]. apply Hall; lia. }
    pose proof (rel_prime_mult p a x Hrel_pa Hrel_px) as Hrel_p_ax.
    pose proof (Zrel_prime_neq_mod_0 (a * x) p ltac:(lia)
      (rel_prime_sym _ _ Hrel_p_ax)) as Hnz.
    pose proof (Z.mod_pos_bound (a * x) p ltac:(lia)) as Hbound.
    lia.
  - apply Z.mod_pos_bound; lia.
Qed.
Lemma prime_mul_residue_preimage__wall_completion :
  forall p a z,
    prime p -> 0 < a < p ->
    In z (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) ->
    exists x,
      (a * x) mod p = z /\
      In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
  intros p a z Hp Ha Hz.
  pose proof (prime_ge_2 p Hp) as Hp2.
  assert (Hrel_ap : rel_prime a p).
  { destruct Hp as [Hpgt Hall]. apply Hall; lia. }
  pose proof (rel_prime_bezout a p Hrel_ap) as Hbez.
  destruct Hbez as [u v Huv].
  exists ((u * z) mod p).
  assert (Hzrange : 1 <= z < p).
  { apply in_lucas_residues__wall_completion in Hz; lia. }
  assert (Hmap : (a * ((u * z) mod p)) mod p = z).
  { rewrite (Z.mul_mod_idemp_r a (u * z) p) by lia.
    replace (a * (u * z)) with ((u * a) * z) by ring.
    assert (((u * a) * z) mod p = z mod p).
    { replace (u * a) with (1 - v * p) by lia.
      replace ((1 - v * p) * z) with (z + (-v * z) * p) by ring.
      rewrite Z.mod_add by lia. reflexivity. }
    rewrite H.
    apply Z.mod_small; lia. }
  split; [exact Hmap|].
  apply in_lucas_residues__wall_completion; [lia|].
  pose proof (Z.mod_pos_bound (u * z) p ltac:(lia)) as Hbound.
  split; [|lia].
  destruct (Z.eq_dec ((u * z) mod p) 0) as [Hzero|Hnz]; [|lia].
  rewrite Hzero in Hmap.
  rewrite Z.mul_0_r in Hmap.
  rewrite Z.mod_0_l in Hmap by lia.
  lia.
Qed.
Lemma lucas_residues_mul_permutation__wall_completion :
  forall p a,
    prime p -> 0 < a < p ->
    Permutation
      (map (fun x => (a * x) mod p)
        (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))))
      (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
  intros p a Hp Ha.
  pose proof (prime_ge_2 p Hp) as Hp2.
  apply NoDup_Permutation.
  - apply NoDup_map_NoDup_ForallPairs.
    + unfold ForallPairs. intros x y Hx Hy Heq.
      eapply prime_mul_mod_cancel__wall_completion.
      * exact Hp.
      * exact Ha.
      * apply in_lucas_residues__wall_completion in Hx; lia.
      * apply in_lucas_residues__wall_completion in Hy; lia.
      * exact Heq.
    + apply NoDup_map_Zof_nat_seq__wall_completion.
  - apply NoDup_map_Zof_nat_seq__wall_completion.
  - intros z.
    rewrite in_map_iff.
    split.
    + intros [x [Hz Hx]].
      subst z.
      now apply prime_mul_residue_in_lucas_residues__wall_completion.
    + intros Hz.
      destruct
        (prime_mul_residue_preimage__wall_completion p a z Hp Ha Hz)
        as [x [Hmap Hx]].
      exists x. auto.
Qed.
Lemma fold_right_Zmul_permutation__wall_completion :
  forall l1 l2,
    Permutation l1 l2 ->
    fold_right Z.mul 1 l1 = fold_right Z.mul 1 l2.
Proof.
  intros l1 l2 Hperm.
  induction Hperm; simpl.
  - reflexivity.
  - now rewrite IHHperm.
  - ring.
  - congruence.
Qed.
Lemma fold_right_Zmul_map_mod__wall_completion :
  forall p a l,
    p <> 0 ->
    fold_right Z.mul 1 (map (fun x => (a * x) mod p) l) mod p =
    (a ^ Z.of_nat (length l) * fold_right Z.mul 1 l) mod p.
Proof.
  intros p a l Hp.
  induction l as [|x xs IH].
  - change (1 mod p = (a ^ 0 * 1) mod p).
    rewrite Z.pow_0_r. ring_simplify. reflexivity.
  - simpl.
    change (Z.pow_pos a (Pos.of_succ_nat (length xs))) with
      (a ^ Z.of_nat (S (length xs))).
    rewrite Nat2Z.inj_succ.
    rewrite Z.pow_succ_r by lia.
    rewrite <-
      (Z.mul_mod_idemp_r ((a * x) mod p)
        (fold_right Z.mul 1 (map (fun x0 => (a * x0) mod p) xs)) p)
      by exact Hp.
    rewrite IH.
    rewrite <-
      (Z.mul_mod (a * x) (a ^ Z.of_nat (length xs) *
        fold_right Z.mul 1 xs) p) by exact Hp.
    replace
      ((a * x) * (a ^ Z.of_nat (length xs) * fold_right Z.mul 1 xs))
      with
      ((a * a ^ Z.of_nat (length xs)) *
        (x * fold_right Z.mul 1 xs)) by ring.
    reflexivity.
Qed.
Lemma mod_eq_divide_sub__wall_completion :
  forall p x y,
    p <> 0 -> x mod p = y mod p -> (p | x - y).
Proof.
  intros p x y Hp Hxy.
  apply Zmod_divide; [exact Hp|].
  rewrite Zminus_mod, Hxy, Z.sub_diag.
  apply Z.mod_0_l; exact Hp.
Qed.
Lemma divide_sub_mod_eq_one__wall_completion :
  forall p x,
    p <> 0 -> (p | x - 1) -> x mod p = 1 mod p.
Proof.
  intros p x Hp Hdiv.
  destruct Hdiv as [k Hk].
  replace x with (1 + k * p) by lia.
  rewrite Z.mod_add by exact Hp.
  reflexivity.
Qed.
Lemma lucas_residues_length__wall_completion :
  forall p,
    1 < p ->
    Z.of_nat (length (map Z.of_nat (seq 1 (Z.to_nat (p - 1))))) =
    p - 1.
Proof.
  intros p Hp.
  rewrite length_map, length_seq.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.
Lemma fermat_little_prime__wall_completion :
  forall p a,
    prime p -> 0 < a < p ->
    a ^ (p - 1) mod p = 1 mod p.
Proof.
  intros p a Hp Ha.
  pose proof (prime_ge_2 p Hp) as Hp2.
  set (residues := map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
  set (P := fold_right Z.mul 1 residues).
  pose proof
    (lucas_residues_mul_permutation__wall_completion p a Hp Ha)
    as Hperm.
  fold residues in Hperm.
  pose proof (fold_right_Zmul_permutation__wall_completion _ _ Hperm)
    as Hprod_eq.
  pose proof (fold_right_Zmul_map_mod__wall_completion p a residues
    ltac:(lia)) as Hmap_mod.
  rewrite Hprod_eq in Hmap_mod.
  assert (Hlength : Z.of_nat (length residues) = p - 1).
  { subst residues.
    apply lucas_residues_length__wall_completion; lia. }
  rewrite Hlength in Hmap_mod.
  fold P in Hmap_mod.
  assert (Hmod : (a ^ (p - 1) * P) mod p = P mod p).
  { symmetry. exact Hmap_mod. }
  assert (Hdiv : (p | (a ^ (p - 1) - 1) * P)).
  { replace ((a ^ (p - 1) - 1) * P)
      with (a ^ (p - 1) * P - P) by ring.
    apply mod_eq_divide_sub__wall_completion; [lia|exact Hmod]. }
  assert (Hrel : rel_prime p P).
  { apply prime_rel_prime; [exact Hp|].
    subst P residues.
    apply prime_product_not_divisible__wall_completion; [exact Hp|].
    apply Forall_forall.
    intros x Hx.
    apply in_lucas_residues__wall_completion in Hx; lia. }
  assert (Hdiv' : (p | a ^ (p - 1) - 1)).
  { replace ((a ^ (p - 1) - 1) * P)
      with (P * (a ^ (p - 1) - 1)) in Hdiv by ring.
    exact (Gauss p P (a ^ (p - 1) - 1) Hdiv Hrel). }
  apply divide_sub_mod_eq_one__wall_completion; [lia|exact Hdiv'].
Qed.
Lemma bird_power_zero__wall_completion : forall p, BirdPower p 0 = 1.
Proof. intros p. unfold BirdPower. reflexivity. Qed.
Lemma bird_power_nonpos__wall_completion : forall p e,
  e <= 0 -> BirdPower p e =
    ((p ^ 1000000005 mod 1000000007) ^ (-e)) mod 1000000007.
Proof.
  intros p e He. unfold BirdPower.
  destruct (0 <=? e) eqn:Htest; [|reflexivity].
  apply Z.leb_le in Htest. assert (e = 0) by lia. subst e.
  reflexivity.
Qed.
Lemma bird_power_inverse__wall_completion : forall p,
  1 <= p <= 1000000006 ->
  (p * (p ^ 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
  intros p Hp.
  rewrite Z.mul_mod_idemp_r by lia.
  replace (p * p ^ 1000000005) with (p ^ 1000000006).
  - exact (fermat_little_prime__wall_completion 1000000007 p
      bird_mod_prime__wall_completion ltac:(lia)).
  - change (p ^ Z.succ 1000000005 = p * p ^ 1000000005).
    rewrite Z.pow_succ_r by lia. reflexivity.
Qed.
Lemma bird_power_succ__wall_completion : forall p e,
  1 <= p <= 1000000006 ->
  BirdPower p (e+1) = (BirdPower p e * p) mod 1000000007.
Proof.
  intros p e Hp.
  destruct (Z_le_gt_dec 0 e) as [He|He].
  - unfold BirdPower.
    assert (H0 : (0 <=? e) = true) by (apply Z.leb_le; lia).
    assert (H1 : (0 <=? e+1) = true) by (apply Z.leb_le; lia).
    rewrite H0, H1, Z.mul_mod_idemp_l by lia.
    replace (e+1) with (Z.succ e) by lia.
    rewrite Z.pow_succ_r by lia.
    f_equal. ring.
  - rewrite !bird_power_nonpos__wall_completion by lia.
    rewrite Z.mul_mod_idemp_l by lia.
    replace (-e) with (Z.succ (-(e+1))) by lia.
    rewrite Z.pow_succ_r by lia.
    pose proof (bird_power_inverse__wall_completion p Hp) as Hinv.
    remember (p ^ 1000000005 mod 1000000007) as q eqn:Hq in *.
    remember (q ^ (-(e+1))) as t eqn:Ht.
    assert (Hrotate : forall q t s : Z, q*t*s = t*(s*q))
      by (intros; ring).
    rewrite (Hrotate q t p).
    rewrite <- (Z.mul_mod_idemp_r t (p*q) 1000000007) by discriminate.
    rewrite Hinv, Z.mul_1_r.
    reflexivity.
Qed.
Lemma bird_power_cancel__wall_completion : forall p x y,
  1 <= p <= 1000000006 ->
  (x*p) mod 1000000007 = (y*p) mod 1000000007 ->
  x mod 1000000007 = y mod 1000000007.
Proof.
  intros p x y Hp H.
  pose proof (bird_power_inverse__wall_completion p Hp) as Hinv.
  remember (p ^ 1000000005 mod 1000000007) as q eqn:Hq in *.
  apply (f_equal (fun z =>
    (z * q) mod 1000000007)) in H.
  rewrite (Z.mul_mod_idemp_l (x*p) q 1000000007),
    (Z.mul_mod_idemp_l (y*p) q 1000000007) in H by discriminate.
  assert (Hassoc : forall q t s : Z, q*t*s = q*(t*s))
    by (intros; ring).
  rewrite (Hassoc x p q), (Hassoc y p q) in H.
  rewrite <- (Z.mul_mod_idemp_r x (p*q) 1000000007) in H by discriminate.
  rewrite <- (Z.mul_mod_idemp_r y (p*q) 1000000007) in H by discriminate.
  rewrite Hinv, !Z.mul_1_r in H.
  exact H.
Qed.
Lemma bird_signed_power_laws__wall_completion : forall p,
  1 <= p <= 1000000006 ->
  BirdPower p 0 = 1 /\
  forall x y, BirdPower p (x+y) =
    (BirdPower p x * BirdPower p y) mod 1000000007.
Proof.
  intros p Hp. split; [apply bird_power_zero__wall_completion|].
  intros x y. revert y.
  apply Z.bi_induction.
  - intros a b ->. reflexivity.
  - rewrite Z.add_0_r, bird_power_zero__wall_completion, Z.mul_1_r.
    symmetry. unfold BirdPower. apply Z.mod_mod. discriminate.
  - intros y. split; intros IH.
    + replace (x + Z.succ y) with ((x+y)+1) by lia.
      replace (Z.succ y) with (y+1) by lia.
      rewrite !bird_power_succ__wall_completion by exact Hp.
      rewrite IH, !Z.mul_mod_idemp_l, Z.mul_mod_idemp_r by discriminate.
      f_equal. ring.
    + replace (x + Z.succ y) with ((x+y)+1) in IH by lia.
      replace (Z.succ y) with (y+1) in IH by lia.
      rewrite !bird_power_succ__wall_completion in IH by exact Hp.
      rewrite Z.mul_mod_idemp_r in IH by discriminate.
      assert (Hassoc : forall q t s : Z, q*(t*s) = (q*t)*s)
        by (intros; ring).
      rewrite Hassoc in IH.
      pose proof (bird_power_cancel__wall_completion p
        (BirdPower p (x+y)) (BirdPower p x * BirdPower p y) Hp IH) as Hc.
      assert (Hnorm : BirdPower p (x+y) mod 1000000007 = BirdPower p (x+y)).
      { unfold BirdPower. apply Z.mod_mod. discriminate. }
      now rewrite Hnorm in Hc.
Qed.
Lemma bird_sum_empty__wall_completion : forall (A : Type)
  (P : A -> Prop) (HP : Finite P) (f : A -> Z),
  (forall x, ~ P x) -> @Sum.sum A P HP f = 0.
Proof.
  intros A P HP f Hempty.
  transitivity (@Sum.sum A P HP (fun _ => 0)).
  - apply sum_ext. intros x Hx. exfalso. exact (Hempty x Hx).
  - apply sum_zero.
Qed.
Lemma bird_wall_partial_zero__wall_completion : forall a n p i,
  BirdWallPartial a n p i 0 = 0.
Proof.
  intros a n p i. unfold BirdWallPartial.
  rewrite bird_sum_empty__wall_completion.
  - apply Z.mod_0_l. lia.
  - intros x [[Hlo Hhi] _]. lia.
Qed.
Lemma bird_wall_table_advance__wall_completion : forall a n p i ws v,
  1 <= i <= n -> Zlength ws = n+2 ->
  BirdWallTable a n p i i ws ->
  v = BirdWallWeight a n p i -> 0 <= v < 1000000007 ->
  BirdWallTable a n p (i+1) 0 (replace_Znth i v ws).
Proof.
  intros a n p i ws v Hi Hlen [Hbase [Hpast [Hactive [Hfuture Hrange]]]]
    Hv Hvrange.
  unfold BirdWallTable.
  split.
  { rewrite Znth_replace_Znth_Diff by lia. exact Hbase. }
  split.
  { intros j Hj. destruct (Z.eq_dec j i) as [->|Hji].
    - rewrite Znth_replace_Znth_Same by lia. exact Hv.
    - rewrite Znth_replace_Znth_Diff by lia. apply Hpast. lia. }
  split.
  { intros Hnext. rewrite Znth_replace_Znth_Diff by lia.
    rewrite Hfuture by lia. symmetry. apply bird_wall_partial_zero__wall_completion. }
  split.
  { intros j Hj. rewrite Znth_replace_Znth_Diff by lia.
    apply Hfuture. lia. }
  intros j Hj. destruct (Z.eq_dec j i) as [->|Hji].
  - rewrite Znth_replace_Znth_Same by lia. exact Hvrange.
  - rewrite Znth_replace_Znth_Diff by lia. now apply Hrange.
Qed.
Lemma bird_wall_table_sentinel__wall_completion : forall a n p ws,
  1 <= n -> BirdWallTable a n p (n+1) (n+1) ws ->
  BirdWallWeight a n p (n+1) = BirdWallPartial a n p (n+1) (n+1) ->
  BirdWallTable a n p (n+2) 0 ws.
Proof.
  intros a n p ws Hn [Hbase [Hpast [Hactive [Hfuture Hrange]]]] Hcomplete.
  unfold BirdWallTable. split; [exact Hbase|].
  split.
  { intros j Hj. destruct (Z.eq_dec j (n+1)) as [->|Hjneq].
    - rewrite Hcomplete. apply Hactive. lia.
    - apply Hpast. lia. }
  split; [lia|]. split; [intros; lia|exact Hrange].
Qed.
Lemma bird_predecessor_exists__wall_completion : forall alive k,
  1 <= k -> (forall x, In x alive -> 1 <= x) ->
  exists l, (l=0 \/ In l alive) /\ 0 <= l < k /\
    forall x, In x alive -> x < k -> x <= l.
Proof.
  induction alive as [|a alive IH]; intros k Hk Hpos.
  - exists 0. split; [now left|]. split; [lia|]. intros x [].
  - destruct (IH k Hk ltac:(intros x Hx; apply Hpos; now right))
      as [l [Hl [Hlb Hmax]]].
    destruct (Z_lt_ge_dec a k) as [Hak|Hak].
    + destruct (Z_lt_ge_dec l a) as [Hla|Hla].
      * exists a. split; [right; now left|]. split.
        { pose proof (Hpos a (or_introl eq_refl)). lia. }
        intros x [<-|Hx] Hxk; [lia|]. pose proof (Hmax x Hx Hxk). lia.
      * exists l. split.
        { destruct Hl as [->|Hl]; [now left|right; now right]. }
        split; [exact Hlb|]. intros x [<-|Hx] Hxk; [lia|now apply Hmax].
    + exists l. split.
      { destruct Hl as [->|Hl]; [now left|right; now right]. }
      split; [exact Hlb|]. intros x [<-|Hx] Hxk; [lia|now apply Hmax].
Qed.
Lemma bird_successor_exists__wall_completion : forall alive m k,
  k <= m -> (forall x, In x alive -> x <= m) ->
  exists r, (r=m+1 \/ In r alive) /\ k < r <= m+1 /\
    forall x, In x alive -> k < x -> r <= x.
Proof.
  induction alive as [|a alive IH]; intros m k Hk Hbound.
  - exists (m+1). split; [now left|]. split; [lia|]. intros x [].
  - destruct (IH m k Hk ltac:(intros x Hx; apply Hbound; now right))
      as [r [Hr [Hrb Hmin]]].
    destruct (Z_lt_ge_dec k a) as [Hka|Hka].
    + destruct (Z_lt_ge_dec a r) as [Har|Har].
      * exists a. split; [right; now left|]. split.
        { pose proof (Hbound a (or_introl eq_refl)). lia. }
        intros x [<-|Hx] Hkx; [lia|]. pose proof (Hmin x Hx Hkx). lia.
      * exists r. split.
        { destruct Hr as [->|Hr]; [now left|right; now right]. }
        split; [exact Hrb|]. intros x [<-|Hx] Hkx; [lia|now apply Hmin].
    + exists r. split.
      { destruct Hr as [->|Hr]; [now left|right; now right]. }
      split; [exact Hrb|]. intros x [<-|Hx] Hkx; [lia|now apply Hmin].
Qed.
Lemma bird_neighbors__wall_completion : forall m alive x,
  1 <= x <= m -> (forall j, In j alive -> 1 <= j <= m) ->
  exists l r,
    (l=0 \/ In l alive) /\ (r=m+1 \/ In r alive) /\
    l < x < r /\ (forall j, In j alive -> l < j < r -> j=x).
Proof.
  intros m alive x Hx Hbound.
  destruct (bird_predecessor_exists__wall_completion alive x ltac:(lia)
    ltac:(intros j Hj; specialize (Hbound j Hj); lia))
    as [l [Hl [Hlb Hmax]]].
  destruct (bird_successor_exists__wall_completion alive m x ltac:(lia)
    ltac:(intros j Hj; specialize (Hbound j Hj); lia))
    as [r [Hr [Hrb Hmin]]].
  exists l,r. split; [exact Hl|]. split; [exact Hr|]. split; [lia|].
  intros j Hj Hjrange. destruct (Z_lt_ge_dec j x).
  - pose proof (Hmax j Hj ltac:(lia)). lia.
  - destruct (Z.eq_dec j x); [assumption|].
    pose proof (Hmin j Hj ltac:(lia)). lia.
Qed.
Lemma bird_erase_run_incl__wall_completion : forall m b alive next,
  clos_refl_trans (list Z) (BirdErase m b) alive next ->
  forall x, In x next -> In x alive.
Proof.
  intros m b alive next Hrun.
  induction Hrun as [s t [i [Hi ->]]|s|s t u Hst IHst Htu IHtu];
    intros x Hx.
  - now apply in_remove in Hx as [Hx _].
  - exact Hx.
  - apply IHst. now apply IHtu.
Qed.
Lemma bird_erase_run_bounds__wall_completion : forall m b alive,
  0 <= m ->
  clos_refl_trans (list Z) (BirdErase m b) (Zrange 1 (m+1)) alive ->
  forall x, In x alive -> 1 <= x <= m.
Proof.
  intros m b alive Hm Hrun x Hx.
  pose proof (bird_erase_run_incl__wall_completion m b
    (Zrange 1 (m+1)) alive Hrun x Hx) as Hinitial.
  apply In_Zrange in Hinitial. lia.
Qed.
Lemma bird_erasable_read_ext__wall_completion : forall m b c alive,
  (forall x, In x alive -> Znth (x-1) b 0 = Znth (x-1) c 0) ->
  forall x, BirdErasable m b alive x <-> BirdErasable m c alive x.
Proof.
  intros m b c alive Hread x. unfold BirdErasable.
  split.
  - intros [Hx [l [r [Hl [Hr [Hrange [Hgap Hmem]]]]]]].
    split; [exact Hx|]. exists l,r.
    split; [exact Hl|]. split; [exact Hr|].
    split; [exact Hrange|]. split; [exact Hgap|].
    rewrite <- Hread by exact Hx. exact Hmem.
  - intros [Hx [l [r [Hl [Hr [Hrange [Hgap Hmem]]]]]]].
    split; [exact Hx|]. exists l,r.
    split; [exact Hl|]. split; [exact Hr|].
    split; [exact Hrange|]. split; [exact Hgap|].
    rewrite Hread by exact Hx. exact Hmem.
Qed.
Lemma bird_erasable_prefix__wall_completion : forall m b alive k x,
  0 <= k <= m -> In k alive -> BirdErasable m b alive x -> x < k ->
  BirdErasable k b (filter (fun j => j <=? k) alive) x.
Proof.
  intros m b alive k x Hk Hkin
    [Hx [l [r [Hl [Hr [Hrange [Hgap Hmem]]]]]]] Hxk.
  assert (Hrk : r <= k).
  { destruct (Z_le_gt_dec r k); [assumption|].
    pose proof (Hgap k Hkin ltac:(lia)). lia. }
  assert (Hrin : In r alive).
  { destruct Hr as [Hr|Hr]; [lia|exact Hr]. }
  split.
  { apply filter_In. split; [exact Hx|apply Z.leb_le; lia]. }
  exists l,r. split.
  { destruct Hl as [->|Hl]; [now left|right].
    apply filter_In. split; [exact Hl|apply Z.leb_le; lia]. }
  split.
  { right. apply filter_In. split; [exact Hrin|now apply Z.leb_le]. }
  split; [exact Hrange|]. split; [|exact Hmem].
  intros j Hj Hjrange. apply filter_In in Hj as [Hj _].
  now apply Hgap.
Qed.
Lemma bird_filter_remove__wall_completion : forall (f : Z -> bool) alive x,
  filter f (remove Z.eq_dec x alive) = remove Z.eq_dec x (filter f alive).
Proof.
  intros f alive x. induction alive as [|a alive IH]; simpl; [reflexivity|].
  destruct (Z.eq_dec x a) as [Hxa|Hxa].
  - subst a. destruct (f x) eqn:Hfx; simpl; rewrite ?Hfx;
      destruct (Z.eq_dec x x); try contradiction; exact IH.
  - destruct (f a) eqn:Hfa; simpl; rewrite ?Hfa; try destruct (Z.eq_dec x a);
      try contradiction; now rewrite IH.
Qed.
Lemma bird_erase_run_prefix__wall_completion : forall m b alive t,
  clos_refl_trans (list Z) (BirdErase m b) alive t ->
  forall k, 0 <= k <= m -> In k t ->
  clos_refl_trans (list Z) (BirdErase k b)
    (filter (fun j => j <=? k) alive) (filter (fun j => j <=? k) t).
Proof.
  intros m b alive t Hrun.
  induction Hrun as [s t [x [Hx ->]]|s|s t u Hst IHst Htu IHtu];
    intros k Hk Hkin.
  - apply in_remove in Hkin as [Hkin Hkx].
    rewrite bird_filter_remove__wall_completion.
    destruct (Z_lt_ge_dec x k) as [Hxk|Hxk].
    + apply rt_step. exists x. split; [|reflexivity].
      eapply bird_erasable_prefix__wall_completion; eassumption.
    + rewrite notin_remove.
      * apply rt_refl.
      * intros Hxin. apply filter_In in Hxin as [_ Htest].
        apply Z.leb_le in Htest. lia.
  - apply rt_refl.
  - eapply rt_trans.
    + apply IHst; [exact Hk|].
      eapply bird_erase_run_incl__wall_completion; eassumption.
    + now apply IHtu.
Qed.
Lemma bird_erase_run_read_ext__wall_completion : forall m b alive t,
  clos_refl_trans (list Z) (BirdErase m b) alive t ->
  forall c, (forall x, In x alive -> Znth (x-1) b 0 = Znth (x-1) c 0) ->
  clos_refl_trans (list Z) (BirdErase m c) alive t.
Proof.
  intros m b alive t Hrun.
  induction Hrun as [s t [i [Hi ->]]|s|s t u Hst IHst Htu IHtu];
    intros c Hread.
  - apply rt_step. exists i. split; [|reflexivity].
    apply (proj1 (bird_erasable_read_ext__wall_completion m b c s Hread i)).
    exact Hi.
  - apply rt_refl.
  - eapply rt_trans.
    + now apply IHst.
    + apply IHtu. intros x Hx. apply Hread.
      eapply bird_erase_run_incl__wall_completion; eassumption.
Qed.
Lemma bird_terminal_prefix__wall_completion : forall m b alive k,
  1 <= k <= m -> In k alive ->
  (forall j, In j alive -> 1 <= j <= m) ->
  (forall x, ~ BirdErasable m b alive x) ->
  forall x, ~ BirdErasable k b (filter (fun j => j <=? k) alive) x.
Proof.
  intros m b alive k Hk Hkin Hbounds Hterminal x
    [Hx [l [r [Hl [Hr [Hrange [Hgap Hmem]]]]]]].
  apply filter_In in Hx as [Hxin Hxle]. apply Z.leb_le in Hxle.
  assert (Hkfilter : In k (filter (fun j => j <=? k) alive)).
  { apply filter_In. split; [exact Hkin|apply Z.leb_le; lia]. }
  apply (Hterminal x). split; [exact Hxin|].
  destruct (Z_lt_ge_dec x k) as [Hxlt|Hxge].
  - assert (Hrk : r <= k).
    { destruct (Z_le_gt_dec r k); [assumption|].
      pose proof (Hgap k Hkfilter ltac:(lia)). lia. }
    exists l,r. split.
    { destruct Hl as [->|Hl]; [now left|right].
      now apply filter_In in Hl as [Hl _]. }
    split.
    { right. destruct Hr as [Hr|Hr]; [lia|].
      now apply filter_In in Hr as [Hr _]. }
    split; [exact Hrange|]. split; [|exact Hmem].
    intros j Hj Hjrange. apply Hgap; [|exact Hjrange].
    apply filter_In. split; [exact Hj|apply Z.leb_le; lia].
  - assert (Exk : x=k) by lia. subst x.
    assert (Er : r=k+1).
    { destruct Hr as [Hr|Hr]; [exact Hr|].
      apply filter_In in Hr as [_ Htest]. apply Z.leb_le in Htest. lia. }
    destruct (bird_successor_exists__wall_completion alive m k ltac:(lia)
      ltac:(intros j Hj; specialize (Hbounds j Hj); lia))
      as [r' [Hr' [Hr'range Hr'min]]].
    exists l,r'. split.
    { destruct Hl as [->|Hl]; [now left|right].
      now apply filter_In in Hl as [Hl _]. }
    split; [exact Hr'|]. split; [lia|]. split; [|lia].
    intros j Hj Hjrange. destruct (Z_le_gt_dec j k) as [Hjk|Hjk].
    + apply Hgap; [|lia]. apply filter_In.
      split; [exact Hj|now apply Z.leb_le].
    + pose proof (Hr'min j Hj ltac:(lia)). lia.
Qed.
Lemma bird_Zrange_split__wall_completion : forall lo mid hi,
  lo <= mid <= hi -> Zrange lo hi = Zrange lo mid ++ Zrange mid hi.
Proof.
  intros lo mid hi Hbound. unfold Zrange.
  replace (Z.to_nat (hi-lo))
    with (Z.to_nat (mid-lo) + Z.to_nat (hi-mid))%nat by lia.
  rewrite Zrange_aux_app.
  replace (lo + Z.of_nat (Z.to_nat (mid-lo))) with mid by lia.
  reflexivity.
Qed.
Lemma bird_filter_all__wall_completion : forall (f : Z -> bool) alive,
  (forall x, In x alive -> f x = true) -> filter f alive = alive.
Proof.
  intros f alive. induction alive as [|a alive IH]; intros H; [reflexivity|].
  simpl. rewrite H by now left. f_equal. apply IH.
  intros x Hx. apply H. now right.
Qed.
Lemma bird_filter_none__wall_completion : forall (f : Z -> bool) alive,
  (forall x, In x alive -> f x = false) -> filter f alive = [].
Proof.
  intros f alive. induction alive as [|a alive IH]; intros H; [reflexivity|].
  simpl. rewrite H by now left. apply IH.
  intros x Hx. apply H. now right.
Qed.
Lemma bird_Zrange_prefix__wall_completion : forall m k,
  1 <= k <= m ->
  filter (fun j => j <=? k) (Zrange 1 (m+1)) = Zrange 1 (k+1).
Proof.
  intros m k Hbound.
  rewrite (bird_Zrange_split__wall_completion 1 (k+1) (m+1)) by lia.
  rewrite filter_app.
  rewrite bird_filter_all__wall_completion.
  - rewrite bird_filter_none__wall_completion.
    + apply app_nil_r.
    + intros x Hx. apply In_Zrange in Hx. apply Z.leb_gt. lia.
  - intros x Hx. apply In_Zrange in Hx. apply Z.leb_le. lia.
Qed.
Lemma bird_terminal_interval_cut__wall_completion : forall a n e b alive j,
  0 <= Z.min e n -> 1 <= j <= Z.min e n ->
  clos_refl_trans (list Z) (BirdErase (Z.min e n) b)
    (Zrange 1 (Z.min e n+1)) alive ->
  (forall x, ~ BirdErasable (Z.min e n) b alive x) ->
  (forall x, In x alive -> Znth (x-1) b 0 = Znth x a 0) ->
  In j alive -> BirdWallPrefix a n j (sublist 0 j b).
Proof.
  intros a n e b alive j Hm Hj Hrun Hterm Hmemory Hjin.
  assert (Hjn : j <= n) by (pose proof (Z.le_min_r e n); lia).
  assert (Hbounds : forall x, In x alive -> 1 <= x <= Z.min e n).
  { eapply bird_erase_run_bounds__wall_completion; eassumption. }
  assert (Hfilterbounds : forall x,
    In x (filter (fun x => x <=? j) alive) -> 1 <= x <= j).
  { intros x Hx. apply filter_In in Hx as [Hx Hle].
    apply Z.leb_le in Hle. specialize (Hbounds x Hx). lia. }
  assert (Hread : forall x, In x (filter (fun x => x <=? j) alive) ->
    Znth (x-1) b 0 = Znth (x-1) (sublist 0 j b) 0).
  { intros x Hx. specialize (Hfilterbounds x Hx).
    rewrite Znth_sublist0 by lia. reflexivity. }
  unfold BirdWallPrefix. rewrite Z.min_l by exact Hjn.
  exists (filter (fun x => x <=? j) alive).
  split.
  { pose proof (bird_erase_run_prefix__wall_completion
      (Z.min e n) b (Zrange 1 (Z.min e n+1)) alive Hrun j ltac:(lia) Hjin)
      as Hprefixrun.
    rewrite bird_Zrange_prefix__wall_completion in Hprefixrun by lia.
    eapply bird_erase_run_read_ext__wall_completion; [exact Hprefixrun|].
    intros x Hx. apply In_Zrange in Hx.
    rewrite Znth_sublist0 by lia. reflexivity. }
  split.
  { intros x Hx. apply (bird_terminal_prefix__wall_completion
      (Z.min e n) b alive j Hj Hjin Hbounds Hterm x).
    apply (proj2 (bird_erasable_read_ext__wall_completion
      j b (sublist 0 j b) (filter (fun x => x <=? j) alive) Hread x)).
    exact Hx. }
  split.
  { intros x Hx. rewrite <- Hread by exact Hx.
    apply filter_In in Hx as [Hx _]. now apply Hmemory. }
  intros _. apply filter_In. split; [exact Hjin|apply Z.leb_le; lia].
Qed.
Lemma bird_Znth_map__wall_completion : forall (f : Z -> Z) l i,
  0 <= i < Zlength l -> Znth i (map f l) 0 = f (Znth i l 0).
Proof.
  intros f l i Hbound. unfold Znth.
  apply map_nth_len. rewrite Zlength_correct in Hbound. lia.
Qed.
Lemma bird_gap_read__wall_completion : forall m b j i x,
  Zlength b = m -> 0 <= j /\ j < i <= m+1 -> j < x < i ->
  Znth (x-j-1) (map (fun v => v-j) (sublist j (i-1) b)) 0 =
    Znth (x-1) b 0 - j.
Proof.
  intros m b j i x Hlen Hrange Hx.
  rewrite bird_Znth_map__wall_completion.
  - rewrite Znth_sublist by lia. f_equal. f_equal. lia.
  - rewrite Zlength_sublist by lia. lia.
Qed.
Lemma bird_erasable_gap__wall_completion : forall m b alive j i x,
  Zlength b = m -> 0 <= j /\ j < i <= m+1 ->
  (j=0 \/ In j alive) -> (i=m+1 \/ In i alive) ->
  (forall y, In y alive -> 1 <= y <= m) ->
  BirdErasable m b alive x -> j < x < i ->
  BirdErasable (i-j-1) (map (fun v => v-j) (sublist j (i-1) b))
    (map (fun y => y-j)
      (filter (fun y => andb (j <? y) (y <? i)) alive)) (x-j).
Proof.
  intros m b alive j i x Hlen Hrange Hj Hi Hbounds
    [Hx [l [r [Hl [Hr [Hlr [Hgap Hmem]]]]]]] Hxrange.
  assert (Hlj : j <= l).
  { destruct Hj as [->|Hjin].
    - destruct Hl as [->|Hl]; [lia|]. specialize (Hbounds l Hl). lia.
    - destruct (Z_le_gt_dec j l); [assumption|].
      pose proof (Hgap j Hjin ltac:(lia)). lia. }
  assert (Hri : r <= i).
  { destruct Hi as [->|Hiin].
    - destruct Hr as [->|Hr]; [lia|]. specialize (Hbounds r Hr). lia.
    - destruct (Z_le_gt_dec r i); [assumption|].
      pose proof (Hgap i Hiin ltac:(lia)). lia. }
  split.
  { apply in_map_iff. exists x. split; [reflexivity|].
    apply filter_In. split; [exact Hx|]. apply Bool.andb_true_iff.
    split; apply Z.ltb_lt; lia. }
  exists (l-j), (r-j). split.
  { destruct (Z.eq_dec l j) as [->|Hljneq]; [left; lia|right].
    apply in_map_iff. exists l. split; [reflexivity|]. apply filter_In.
    split.
    - destruct Hl as [Hl|Hl]; [lia|exact Hl].
    - apply Bool.andb_true_iff. split; apply Z.ltb_lt; lia. }
  split.
  { destruct (Z.eq_dec r i) as [->|Hrine]; [left; lia|right].
    apply in_map_iff. exists r. split; [reflexivity|]. apply filter_In.
    split.
    - destruct Hr as [Hr|Hr]; [lia|exact Hr].
    - apply Bool.andb_true_iff. split; apply Z.ltb_lt; lia. }
  split; [lia|]. split.
  - intros y Hy Hyrange. apply in_map_iff in Hy as [z [<- Hz]].
    apply filter_In in Hz as [Hz _].
    pose proof (Hgap z Hz ltac:(lia)). lia.
  - rewrite (bird_gap_read__wall_completion m b j i x Hlen Hrange Hxrange).
    lia.
Qed.
Lemma bird_map_remove__wall_completion : forall (f : Z -> Z) alive x,
  (forall u v, f u=f v -> u=v) ->
  map f (remove Z.eq_dec x alive) = remove Z.eq_dec (f x) (map f alive).
Proof.
  intros f alive x Hinj. induction alive as [|a alive IH]; simpl; [reflexivity|].
  destruct (Z.eq_dec x a) as [->|Hxa].
  - destruct (Z.eq_dec (f a) (f a)); [exact IH|contradiction].
  - destruct (Z.eq_dec (f x) (f a)) as [Hfxa|Hfxa].
    + exfalso. apply Hxa. now apply Hinj.
    + simpl. now rewrite IH.
Qed.
Lemma bird_erase_run_gap__wall_completion : forall m b alive t,
  Zlength b = m ->
  clos_refl_trans (list Z) (BirdErase m b) alive t ->
  forall j i, (0 <= j /\ j < i <= m+1) ->
  (j=0 \/ In j t) -> (i=m+1 \/ In i t) ->
  (forall y, In y alive -> 1 <= y <= m) ->
  clos_refl_trans (list Z)
    (BirdErase (i-j-1) (map (fun v => v-j) (sublist j (i-1) b)))
    (map (fun y => y-j)
      (filter (fun y => andb (j <? y) (y <? i)) alive))
    (map (fun y => y-j)
      (filter (fun y => andb (j <? y) (y <? i)) t)).
Proof.
  intros m b alive t Hlen Hrun.
  induction Hrun as [s t [x [Hx ->]]|s|s t u Hst IHst Htu IHtu];
    intros j i Hrange Hj Hi Hbounds.
  - assert (Hjstart : j=0 \/ In j s).
    { destruct Hj as [Hj|Hj]; [now left|right]. now apply in_remove in Hj as [Hj _]. }
    assert (Histart : i=m+1 \/ In i s).
    { destruct Hi as [Hi|Hi]; [now left|right]. now apply in_remove in Hi as [Hi _]. }
    rewrite bird_filter_remove__wall_completion.
    destruct (andb (j <? x) (x <? i)) eqn:Htest.
    + apply Bool.andb_true_iff in Htest as [Hjx Hxi].
      apply Z.ltb_lt in Hjx, Hxi.
      rewrite bird_map_remove__wall_completion by (intros; lia).
      apply rt_step. exists (x-j). split; [|reflexivity].
      eapply bird_erasable_gap__wall_completion; eauto; lia.
    + rewrite notin_remove.
      * apply rt_refl.
      * intros Hxin. apply filter_In in Hxin as [_ Htrue]. congruence.
  - apply rt_refl.
  - eapply rt_trans.
    + apply IHst; [exact Hrange| | |exact Hbounds].
      * destruct Hj as [Hj|Hj]; [now left|right].
        eapply bird_erase_run_incl__wall_completion; eassumption.
      * destruct Hi as [Hi|Hi]; [now left|right].
        eapply bird_erase_run_incl__wall_completion; eassumption.
    + apply IHtu; [exact Hrange|exact Hj|exact Hi|].
      intros y Hy. apply Hbounds.
      eapply bird_erase_run_incl__wall_completion; eassumption.
Qed.
Lemma bird_erasable_memory_bounds__wall_completion : forall m b alive x,
  (forall y, In y alive -> 1 <= y <= m) ->
  BirdErasable m b alive x -> 0 < Znth (x-1) b 0 < m+1.
Proof.
  intros m b alive x Hbounds
    [Hx [l [r [Hl [Hr [Hlr [Hgap Hmem]]]]]]].
  assert (Hlbound : 0 <= l).
  { destruct Hl as [->|Hl]; [lia|]. specialize (Hbounds l Hl). lia. }
  assert (Hrbound : r <= m+1).
  { destruct Hr as [->|Hr]; [lia|]. specialize (Hbounds r Hr). lia. }
  lia.
Qed.
Lemma bird_erased_memory_bounds__wall_completion : forall m b alive t,
  clos_refl_trans (list Z) (BirdErase m b) alive t ->
  (forall y, In y alive -> 1 <= y <= m) ->
  forall x, In x alive -> ~ In x t -> 0 < Znth (x-1) b 0 < m+1.
Proof.
  intros m b alive t Hrun.
  induction Hrun as [s t [i [Hi ->]]|s|s t u Hst IHst Htu IHtu];
    intros Hbounds x Hxin Hxnot.
  - destruct (Z.eq_dec x i) as [->|Hxi].
    + eapply bird_erasable_memory_bounds__wall_completion; eassumption.
    + exfalso. apply Hxnot. now apply in_in_remove.
  - contradiction.
  - destruct (in_dec Z.eq_dec x t) as [Hxt|Hxt].
    + apply IHtu; [|exact Hxt|exact Hxnot].
      intros y Hy. apply Hbounds.
      eapply bird_erase_run_incl__wall_completion; eassumption.
    + now apply IHst.
Qed.
Lemma bird_complete_street_values__wall_completion : forall m b,
  0 <= m -> Zlength b = m ->
  clos_refl_trans (list Z) (BirdErase m b) (Zrange 1 (m+1)) [] ->
  Forall (fun x => 1 <= x < m+1) b.
Proof.
  intros m b Hm Hlen Hrun. apply Forall_forall.
  intros v Hv. apply (In_nth b v 0) in Hv as [k [Hk Hvalue]].
  assert (Hbound : 0 < Znth (Z.of_nat k) b 0 < m+1).
  { replace (Z.of_nat k) with ((Z.of_nat k+1)-1) by lia.
    eapply bird_erased_memory_bounds__wall_completion; [exact Hrun| | |].
    - intros y Hy. apply In_Zrange in Hy. lia.
    - apply In_Zrange. rewrite Zlength_correct in Hlen. lia.
    - simpl. tauto. }
  unfold Znth in Hbound. rewrite Nat2Z.id in Hbound.
  rewrite Hvalue in Hbound. lia.
Qed.
Lemma bird_map_Zrange_aux_shift__wall_completion : forall len lo j,
  map (fun x => x-j) (Zrange_aux lo len) = Zrange_aux (lo-j) len.
Proof.
  induction len as [|len IH]; intros lo j; [reflexivity|].
  simpl. f_equal. rewrite IH.
  replace (lo+1-j) with (lo-j+1) by lia. reflexivity.
Qed.
Lemma bird_map_Zrange_shift__wall_completion : forall lo hi j,
  map (fun x => x-j) (Zrange lo hi) = Zrange (lo-j) (hi-j).
Proof.
  intros lo hi j. unfold Zrange.
  rewrite bird_map_Zrange_aux_shift__wall_completion.
  replace (hi-j-(lo-j)) with (hi-lo) by lia. reflexivity.
Qed.
Lemma bird_Zrange_gap__wall_completion : forall m j i,
  0 <= j /\ j < i <= m+1 ->
  filter (fun x => andb (j <? x) (x <? i)) (Zrange 1 (m+1)) =
    Zrange (j+1) i.
Proof.
  intros m j i Hrange.
  rewrite (bird_Zrange_split__wall_completion 1 (j+1) (m+1)) by lia.
  rewrite (bird_Zrange_split__wall_completion (j+1) i (m+1)) by lia.
  rewrite !filter_app.
  rewrite (bird_filter_none__wall_completion
    (fun x => andb (j <? x) (x <? i)) (Zrange 1 (j+1))).
  2: { intros x Hx. apply In_Zrange in Hx.
    apply Bool.andb_false_iff. left. apply Z.ltb_ge. lia. }
  rewrite (bird_filter_all__wall_completion
    (fun x => andb (j <? x) (x <? i)) (Zrange (j+1) i)).
  2: { intros x Hx. apply In_Zrange in Hx.
    apply Bool.andb_true_iff. split; apply Z.ltb_lt; lia. }
  rewrite (bird_filter_none__wall_completion
    (fun x => andb (j <? x) (x <? i)) (Zrange i (m+1))).
  2: { intros x Hx. apply In_Zrange in Hx.
    apply Bool.andb_false_iff. right. apply Z.ltb_ge. lia. }
  simpl. apply app_nil_r.
Qed.
Lemma bird_complete_gap_cut__wall_completion : forall m b alive j i,
  Zlength b = m -> (0 <= j /\ j < i <= m+1) ->
  clos_refl_trans (list Z) (BirdErase m b) (Zrange 1 (m+1)) alive ->
  (j=0 \/ In j alive) -> (i=m+1 \/ In i alive) ->
  (forall x, In x alive -> ~ (j < x < i)) ->
  Zlength (map (fun v => v-j) (sublist j (i-1) b)) = i-j-1 /\
  Forall (fun x => 1 <= x < (i-j-1)+1)
    (map (fun v => v-j) (sublist j (i-1) b)) /\
  clos_refl_trans (list Z)
    (BirdErase (i-j-1) (map (fun v => v-j) (sublist j (i-1) b)))
    (Zrange 1 ((i-j-1)+1)) [].
Proof.
  intros m b alive j i Hlen Hrange Hrun Hj Hi Hnogap.
  assert (Hgaplen : Zlength (map (fun v => v-j) (sublist j (i-1) b)) = i-j-1).
  { rewrite Zlength_correct, length_map, <- Zlength_correct.
    rewrite Zlength_sublist by lia. lia. }
  assert (Hgaprun : clos_refl_trans (list Z)
    (BirdErase (i-j-1) (map (fun v => v-j) (sublist j (i-1) b)))
    (Zrange 1 ((i-j-1)+1)) []).
  { pose proof (bird_erase_run_gap__wall_completion m b
      (Zrange 1 (m+1)) alive Hlen Hrun j i Hrange Hj Hi
      ltac:(intros y Hy; apply In_Zrange in Hy; lia)) as Hcut.
    rewrite bird_Zrange_gap__wall_completion in Hcut by exact Hrange.
    rewrite bird_map_Zrange_shift__wall_completion in Hcut.
    replace (j+1-j) with 1 in Hcut by lia.
    replace (Zrange 1 (i-j)) with (Zrange 1 ((i-j-1)+1)) in Hcut
      by (f_equal; lia).
    rewrite bird_filter_none__wall_completion in Hcut.
    - exact Hcut.
    - intros x Hx. apply Bool.andb_false_iff.
      destruct (Z_lt_ge_dec j x) as [Hjx|Hjx].
      + right. apply Z.ltb_ge. specialize (Hnogap x Hx). lia.
      + left. apply Z.ltb_ge. lia. }
  split; [exact Hgaplen|]. split; [|exact Hgaprun].
  apply bird_complete_street_values__wall_completion; [lia|exact Hgaplen|exact Hgaprun].
Qed.
Lemma bird_wall_left_compatible__wall_completion : forall m b alive j i,
  (forall y, In y alive -> 1 <= y <= m) ->
  (forall x, ~ BirdErasable m b alive x) ->
  (j=0 \/ In j alive) -> j < i ->
  (i=m+1 \/ In i alive) ->
  (forall x, In x alive -> ~ (j < x < i)) ->
  j=0 \/ Znth (j-1) b 0 <= j \/ i <= Znth (j-1) b 0.
Proof.
  intros m b alive j i Hbounds Hterm Hj Hji Hi Hnogap.
  destruct Hj as [Hj|Hjin]; [now left|]. right.
  destruct (Z_le_gt_dec (Znth (j-1) b 0) j) as [Hmem|Hmem]; [now left|right].
  destruct (Z_le_gt_dec i (Znth (j-1) b 0)) as [Himem|Himem]; [exact Himem|].
  exfalso. apply (Hterm j). split; [exact Hjin|].
  pose proof (Hbounds j Hjin) as Hjbound.
  destruct (bird_predecessor_exists__wall_completion alive j ltac:(lia)
    ltac:(intros y Hy; specialize (Hbounds y Hy); lia))
    as [l [Hl [Hlbound Hlmax]]].
  exists l,i. split; [exact Hl|]. split; [exact Hi|].
  split; [lia|]. split; [|lia].
  intros x Hx Hxrange. destruct (Z_lt_ge_dec x j) as [Hxj|Hxj].
  - pose proof (Hlmax x Hx Hxj). lia.
  - specialize (Hnogap x Hx). lia.
Qed.
Lemma bird_wall_right_compatible__wall_completion : forall i b alive j,
  1 <= i -> In i alive ->
  (forall y, In y alive -> 1 <= y <= i) ->
  (forall x, ~ BirdErasable i b alive x) ->
  (j=0 \/ In j alive) -> j < i ->
  (forall x, In x alive -> ~ (j < x < i)) ->
  i < Znth (i-1) b 0 \/ Znth (i-1) b 0 <= j.
Proof.
  intros i b alive j Hi Hiin Hbounds Hterm Hj Hji Hnogap.
  destruct (Z_lt_ge_dec i (Znth (i-1) b 0)) as [Hmem|Hmem]; [now left|right].
  destruct (Z_le_gt_dec (Znth (i-1) b 0) j) as [Hmemj|Hmemj]; [exact Hmemj|].
  exfalso. apply (Hterm i). split; [exact Hiin|].
  exists j,(i+1). split; [exact Hj|]. split; [now left|].
  split; [lia|]. split; [|lia].
  intros x Hx Hxrange. specialize (Hnogap x Hx).
  specialize (Hbounds x Hx). lia.
Qed.
Lemma bird_Forall_sublist__wall_completion : forall (P : Z -> Prop) b lo hi,
  Forall P b -> Forall P (sublist lo hi b).
Proof.
  intros P b lo hi H. unfold sublist.
  rewrite <- (firstn_skipn (Z.to_nat hi) b) in H at 1.
  apply Forall_app in H as [Hfirst _].
  rewrite <- (firstn_skipn (Z.to_nat lo) (firstn (Z.to_nat hi) b)) in Hfirst at 1.
  now apply Forall_app in Hfirst as [_ Hskip].
Qed.
Lemma bird_wall_predecessor_cut__wall_completion : forall a n i b,
  1 <= i <= n -> Zlength b = i ->
  Forall (fun x => 0 <= x < n+1) b -> BirdWallPrefix a n i b ->
  exists j,
    0 <= j < i /\ BirdWallCompatible a n j i /\
    Zlength (sublist 0 j b) = j /\
    Forall (fun x => 0 <= x < n+1) (sublist 0 j b) /\
    (j=0 \/ BirdWallPrefix a n j (sublist 0 j b)) /\
    Zlength (map (fun v => v-j) (sublist j (i-1) b)) = i-j-1 /\
    Forall (fun x => 1 <= x < (i-j-1)+1)
      (map (fun v => v-j) (sublist j (i-1) b)) /\
    clos_refl_trans (list Z)
      (BirdErase (i-j-1) (map (fun v => v-j) (sublist j (i-1) b)))
      (Zrange 1 ((i-j-1)+1)) [] /\
    b = sublist 0 j b ++
      map (fun v => v+j) (map (fun v => v-j) (sublist j (i-1) b)) ++
      [Znth i a 0].
Proof.
  intros a n i b Hi Hlen Hvalues Hwall.
  unfold BirdWallPrefix in Hwall. rewrite Z.min_l in Hwall by lia.
  destruct Hwall as [alive [Hrun [Hterm [Hmemory Hsurvive]]]].
  assert (Hiin : In i alive) by (apply Hsurvive; lia).
  assert (Hbounds : forall x, In x alive -> 1 <= x <= i).
  { eapply bird_erase_run_bounds__wall_completion; [lia|exact Hrun]. }
  destruct (bird_predecessor_exists__wall_completion alive i ltac:(lia)
    ltac:(intros x Hx; specialize (Hbounds x Hx); lia))
    as [j [Hj [Hjbound Hmax]]].
  assert (Hnogap : forall x, In x alive -> ~ (j < x < i)).
  { intros x Hx Hxrange. pose proof (Hmax x Hx ltac:(lia)). lia. }
  assert (Hcompat : BirdWallCompatible a n j i).
  { unfold BirdWallCompatible. split.
    - destruct (bird_wall_left_compatible__wall_completion
        i b alive j i Hbounds Hterm Hj ltac:(lia) (or_intror Hiin) Hnogap)
        as [Hj0|[Hmem|Hmem]].
      + now left.
      + destruct Hj as [Hj0|Hjin]; [now left|].
        right. left. now rewrite <- (Hmemory j Hjin).
      + destruct Hj as [Hj0|Hjin]; [now left|].
        right. right. now rewrite <- (Hmemory j Hjin).
    - destruct (bird_wall_right_compatible__wall_completion i b alive j
        ltac:(lia) Hiin Hbounds Hterm Hj ltac:(lia) Hnogap) as [Hmem|Hmem].
      + right. left. now rewrite <- (Hmemory i Hiin).
      + right. right. now rewrite <- (Hmemory i Hiin). }
  assert (Hprefix : j=0 \/ BirdWallPrefix a n j (sublist 0 j b)).
  { destruct Hj as [Hj0|Hjin]; [now left|right].
    eapply (bird_terminal_interval_cut__wall_completion a n i b alive j).
    - rewrite Z.min_l by lia. lia.
    - rewrite Z.min_l by lia. pose proof (Hbounds j Hjin). lia.
    - rewrite Z.min_l by lia. exact Hrun.
    - rewrite Z.min_l by lia. exact Hterm.
    - exact Hmemory.
    - exact Hjin. }
  destruct (bird_complete_gap_cut__wall_completion i b alive j i Hlen
    ltac:(lia) Hrun Hj (or_intror Hiin) Hnogap)
    as [Hgaplen [Hgapvalues Hgaprun]].
  assert (Hrestore : map (fun v => v+j)
      (map (fun v => v-j) (sublist j (i-1) b)) = sublist j (i-1) b).
  { rewrite map_map. transitivity (map (fun v : Z => v) (sublist j (i-1) b)).
    - apply map_ext. intros v. lia.
    - apply map_id. }
  assert (Hlast : sublist (i-1) i b = [Znth (i-1) b 0]).
  { replace i with ((i-1)+1) at 2 by lia. apply sublist_single. lia. }
  pose proof (sublist_split 0 i j b ltac:(lia) ltac:(lia)) as Hsplit0.
  pose proof (sublist_split j i (i-1) b ltac:(lia) ltac:(lia)) as Hsplit1.
  rewrite (sublist_self b i ltac:(lia)) in Hsplit0.
  rewrite Hsplit1, Hlast, (Hmemory i Hiin) in Hsplit0.
  exists j. split; [exact Hjbound|]. split; [exact Hcompat|].
  split; [rewrite Zlength_sublist by lia; lia|].
  split; [now apply bird_Forall_sublist__wall_completion|].
  split; [exact Hprefix|]. split; [exact Hgaplen|].
  split; [exact Hgapvalues|]. split; [exact Hgaprun|].
  now rewrite Hrestore.
Qed.
Lemma bird_erasable_prefix_lift__wall_completion : forall big small pre full alive right x,
  small <= big -> In small alive ->
  (forall y, In y alive -> 1 <= y <= small) ->
  (forall y, In y right -> small < y <= big) ->
  (forall y, In y alive -> Znth (y-1) pre 0 = Znth (y-1) full 0) ->
  BirdErasable small pre alive x -> x < small ->
  BirdErasable big full (alive++right) x.
Proof.
  intros big small pre full alive right x Hsmall Hsin Hbounds Hright Hread
    [Hx [l [r [Hl [Hr [Hrange [Hgap Hmem]]]]]]] Hxsmall.
  assert (Hrsmall : r <= small).
  { destruct (Z_le_gt_dec r small); [assumption|].
    pose proof (Hgap small Hsin ltac:(lia)). lia. }
  assert (Hrin : In r alive).
  { destruct Hr as [Hr|Hr]; [lia|exact Hr]. }
  split; [apply in_or_app; now left|]. exists l,r. split.
  { destruct Hl as [->|Hl]; [now left|right]. apply in_or_app; now left. }
  split; [right; apply in_or_app; now left|].
  split; [exact Hrange|]. split.
  - intros y Hy Hyrange. apply in_app_or in Hy as [Hy|Hy].
    + now apply Hgap.
    + specialize (Hright y Hy). lia.
  - rewrite <- Hread by exact Hx. exact Hmem.
Qed.
Lemma bird_erase_run_prefix_lift__wall_completion : forall small pre alive t,
  clos_refl_trans (list Z) (BirdErase small pre) alive t ->
  forall big full right, small <= big -> In small t ->
  (forall y, In y alive -> 1 <= y <= small) ->
  (forall y, In y right -> small < y <= big) ->
  (forall y, In y alive -> Znth (y-1) pre 0 = Znth (y-1) full 0) ->
  clos_refl_trans (list Z) (BirdErase big full) (alive++right) (t++right).
Proof.
  intros small pre alive t Hrun.
  induction Hrun as [s t [x [Hx ->]]|s|s t u Hst IHst Htu IHtu];
    intros big full right Hsmall Hsin Hbounds Hright Hread.
  - apply in_remove in Hsin as [Hsin Hsx].
    assert (Hxsmall : x < small).
    { destruct Hx as [Hxin Hrest]. specialize (Hbounds x Hxin). lia. }
    apply rt_step. exists x. split.
    + eapply bird_erasable_prefix_lift__wall_completion; eassumption.
    + rewrite remove_app. rewrite (notin_remove Z.eq_dec right x).
      * reflexivity.
      * intros Hxin. specialize (Hright x Hxin). lia.
  - apply rt_refl.
  - eapply rt_trans.
    + apply IHst; [exact Hsmall| |exact Hbounds|exact Hright|exact Hread].
      eapply bird_erase_run_incl__wall_completion; eassumption.
    + apply IHtu; [exact Hsmall|exact Hsin| |exact Hright|].
      * intros y Hy. apply Hbounds.
        eapply bird_erase_run_incl__wall_completion; eassumption.
      * intros y Hy. apply Hread.
        eapply bird_erase_run_incl__wall_completion; eassumption.
Qed.
Lemma bird_triangular_twice__wall_completion : forall k,
  2 * (k*(k+1)/2) = k*(k+1).
Proof.
  intros k.
  pose proof (Z.mod_pos_bound k 2 ltac:(lia)) as Hmod.
  assert (Hcases : k mod 2=0 \/ k mod 2=1) by lia.
  assert (Heven : (k*(k+1)) mod 2=0).
  { rewrite Z.mul_mod, Z.add_mod by lia.
    destruct Hcases as [Hk|Hk]; rewrite Hk; reflexivity. }
  pose proof (Z.div_mod (k*(k+1)) 2 ltac:(lia)) as Hdiv.
  rewrite Heven in Hdiv. lia.
Qed.
Lemma bird_triangular_add__wall_completion : forall j m,
  (j+m)*(j+m+1)/2 = j*(j+1)/2 + m*(m+1)/2 + j*m.
Proof.
  intros j m.
  pose proof (bird_triangular_twice__wall_completion j).
  pose proof (bird_triangular_twice__wall_completion m).
  pose proof (bird_triangular_twice__wall_completion (j+m)).
  nia.
Qed.
Lemma bird_triangular_succ__wall_completion : forall m,
  (m+1)*(m+2)/2 = m*(m+1)/2 + m+1.
Proof.
  intros m.
  pose proof (bird_triangular_twice__wall_completion m).
  pose proof (bird_triangular_twice__wall_completion (m+1)) as Hnext.
  replace (m+1+1) with (m+2) in Hnext by lia.
  nia.
Qed.
Lemma bird_Zlength_map__wall_completion : forall (f : Z -> Z) l,
  Zlength (map f l) = Zlength l.
Proof. intros f l. rewrite !Zlength_correct, length_map. reflexivity. Qed.
Lemma bird_sum_map_add__wall_completion : forall l j,
  ListLib.sum (map (fun v => v+j) l) = ListLib.sum l + j*Zlength l.
Proof.
  induction l as [|a l IH]; intros j.
  - rewrite Zlength_nil, Z.mul_0_r, Z.add_0_r. reflexivity.
  - change (a+j + ListLib.sum (map (fun v => v+j) l) =
      a + ListLib.sum l + j*Zlength (a::l)).
    rewrite IH, Zlength_cons. ring.
Qed.
Lemma bird_real_weight_exponent__wall_completion : forall pre gap j m v,
  Zlength pre=j -> Zlength gap=m ->
  ListLib.sum (pre ++ map (fun x => x+j) gap ++ [v]) -
    Zlength (pre ++ map (fun x => x+j) gap ++ [v]) *
      (Zlength (pre ++ map (fun x => x+j) gap ++ [v])+1)/2 =
  (ListLib.sum pre - j*(j+1)/2) +
    (ListLib.sum gap - m*(m+1)/2) + (v-(j+m+1)).
Proof.
  intros pre gap j m v Hpre Hgap.
  rewrite !ListLib.sum_app, bird_sum_map_add__wall_completion.
  rewrite !Zlength_app, bird_Zlength_map__wall_completion, Zlength_cons, Zlength_nil.
  rewrite Hpre, Hgap.
  change (ListLib.sum pre + (ListLib.sum gap + j*m + (v+0)) -
    (j+(m+(1+0))) * (j+(m+(1+0))+1)/2 =
    (ListLib.sum pre-j*(j+1)/2) + (ListLib.sum gap-m*(m+1)/2) + (v-(j+m+1))).
  replace (j+(m+(1+0))) with ((j+m)+1) by lia.
  replace ((j+m)+1+1) with ((j+m)+2) by lia.
  rewrite bird_triangular_succ__wall_completion, bird_triangular_add__wall_completion.
  ring.
Qed.
Lemma bird_sentinel_weight_exponent__wall_completion : forall pre gap j m,
  Zlength pre=j -> Zlength gap=m ->
  ListLib.sum (pre ++ map (fun x => x+j) gap) -
    Zlength (pre ++ map (fun x => x+j) gap) *
      (Zlength (pre ++ map (fun x => x+j) gap)+1)/2 =
  (ListLib.sum pre - j*(j+1)/2) + (ListLib.sum gap - m*(m+1)/2).
Proof.
  intros pre gap j m Hpre Hgap.
  rewrite ListLib.sum_app, bird_sum_map_add__wall_completion.
  rewrite Zlength_app, bird_Zlength_map__wall_completion, Hpre, Hgap.
  rewrite bird_triangular_add__wall_completion. ring.
Qed.
Lemma bird_real_weight_factor__wall_completion : forall p pre gap j m v,
  1 <= p <= 1000000006 -> Zlength pre=j -> Zlength gap=m ->
  BirdNormalizedWeight p (pre ++ map (fun x => x+j) gap ++ [v]) =
    (BirdNormalizedWeight p pre * BirdNormalizedWeight p gap *
      BirdPower p (v-(j+m+1))) mod 1000000007.
Proof.
  intros p pre gap j m v Hp Hpre Hgap.
  unfold BirdNormalizedWeight.
  rewrite (bird_real_weight_exponent__wall_completion pre gap j m v Hpre Hgap).
  rewrite Hpre, Hgap.
  pose proof (proj2 (bird_signed_power_laws__wall_completion p Hp)) as Hadd.
  rewrite (Hadd
    ((ListLib.sum pre-j*(j+1)/2)+(ListLib.sum gap-m*(m+1)/2)) (v-(j+m+1))).
  rewrite (Hadd (ListLib.sum pre-j*(j+1)/2) (ListLib.sum gap-m*(m+1)/2)).
  apply Z.mul_mod_idemp_l. lia.
Qed.
Lemma bird_sentinel_weight_factor__wall_completion : forall p pre gap j m,
  1 <= p <= 1000000006 -> Zlength pre=j -> Zlength gap=m ->
  BirdNormalizedWeight p (pre ++ map (fun x => x+j) gap) =
    (BirdNormalizedWeight p pre * BirdNormalizedWeight p gap) mod 1000000007.
Proof.
  intros p pre gap j m Hp Hpre Hgap.
  unfold BirdNormalizedWeight.
  rewrite (bird_sentinel_weight_exponent__wall_completion pre gap j m Hpre Hgap).
  rewrite Hpre, Hgap.
  exact (proj2 (bird_signed_power_laws__wall_completion p Hp)
    (ListLib.sum pre-j*(j+1)/2) (ListLib.sum gap-m*(m+1)/2)).
Qed.
Lemma bird_fold_sum_permutation__wall_completion : forall (A : Type)
  (f : A -> Z) l r, Permutation l r ->
  fold_right (fun x z => f x+z) 0 l = fold_right (fun x z => f x+z) 0 r.
Proof.
  intros A f l r Hperm. induction Hperm; simpl.
  - reflexivity.
  - now rewrite IHHperm.
  - ring.
  - congruence.
Qed.
Lemma bird_fold_map_sum__wall_completion : forall (A B : Type)
  (f : A -> B) (g : B -> Z) l,
  fold_right (fun x z => g x+z) 0 (map f l) =
  fold_right (fun x z => g (f x)+z) 0 l.
Proof.
  intros A B f g l. induction l; simpl; [reflexivity|now rewrite IHl].
Qed.
Lemma bird_sum_bijection__wall_completion : forall (A B : Type)
  (P : A -> Prop) (Q : B -> Prop) (FP : Finite P) (FQ : Finite Q)
  (f : A -> B) (w : B -> Z),
  (forall x, P x -> Q (f x)) ->
  (forall x y, P x -> P y -> f x=f y -> x=y) ->
  (forall y, Q y -> exists x, P x /\ f x=y) ->
  @Sum.sum B Q FQ w = @Sum.sum A P FP (fun x => w (f x)).
Proof.
  intros A B P Q FP FQ f w Hmap Hinj Hsurj.
  assert (Hperm : Permutation (map f (@enum A P FP)) (@enum B Q FQ)).
  { apply NoDup_Permutation.
    - apply Injective_map_NoDup_in.
      + intros x y Hx Hy Hxy. apply Hinj; [| |exact Hxy];
          now apply (proj2 (enum_ok _)).
      + apply enum_nodup.
    - apply enum_nodup.
    - intros y. rewrite in_map_iff. split.
      + intros [x [<- Hx]]. apply (proj1 (enum_ok _)).
        apply Hmap. now apply (proj2 (enum_ok _)).
      + intros Hy. apply (proj2 (enum_ok _)) in Hy.
        destruct (Hsurj y Hy) as [x [Hx Hxy]]. exists x. split; [exact Hxy|].
        now apply (proj1 (enum_ok _)). }
  unfold Sum.sum.
  rewrite <- (bird_fold_sum_permutation__wall_completion B w _ _ Hperm).
  apply bird_fold_map_sum__wall_completion.
Qed.
Lemma bird_sum_product__wall_completion : forall (A B : Type)
  (P : A -> Prop) (Q : B -> Prop) (FP : Finite P) (FQ : Finite Q)
  (f : A -> Z) (g : B -> Z),
  @Sum.sum A P FP (fun x => @Sum.sum B Q FQ (fun y => f x*g y)) =
    @Sum.sum A P FP f * @Sum.sum B Q FQ g.
Proof.
  intros A B P Q FP FQ f g.
  transitivity (@Sum.sum A P FP (fun x => f x * @Sum.sum B Q FQ g)).
  - apply sum_ext. intros x Hx. apply sum_factor_l.
  - apply sum_factor_r.
Qed.
Lemma bird_erasable_gap_lift__wall_completion : forall m j i full gap alive left right x,
  (0 <= j /\ j < i <= m+1) ->
  (forall y, In y alive -> 1 <= y <= i-j-1) ->
  (forall y, In y left -> 1 <= y <= j) ->
  (forall y, In y right -> i <= y <= m) ->
  (j=0 \/ In j left) -> (i=m+1 \/ In i right) ->
  (forall y, In y alive ->
    Znth (y+j-1) full 0 = Znth (y-1) gap 0+j) ->
  BirdErasable (i-j-1) gap alive x ->
  BirdErasable m full (left ++ map (fun y => y+j) alive ++ right) (x+j).
Proof.
  intros m j i full gap alive left right x Hrange Hbounds Hleft Hright
    Hj Hi Hread [Hx [l [r [Hl [Hr [Hlr [Hgap Hmem]]]]]]].
  assert (Hlbound : 0 <= l).
  { destruct Hl as [->|Hl]; [lia|]. specialize (Hbounds l Hl). lia. }
  assert (Hrbound : r <= i-j).
  { destruct Hr as [Hr|Hr]; [lia|]. specialize (Hbounds r Hr). lia. }
  split.
  { apply in_or_app. right. apply in_or_app. left.
    apply in_map_iff. exists x. now split. }
  exists (l+j),(r+j). split.
  { destruct Hl as [Hl|Hl].
    - subst l. destruct Hj as [Hj|Hj].
      + left. lia.
      + right. apply in_or_app. left. now replace (0+j) with j by lia.
    - right. apply in_or_app. right. apply in_or_app. left.
      apply in_map_iff. exists l. now split. }
  split.
  { destruct Hr as [Hr|Hr].
    - assert (Er : r+j=i) by lia. rewrite Er.
      destruct Hi as [Hi|Hi]; [now left|right].
      apply in_or_app. right. apply in_or_app. now right.
    - right. apply in_or_app. right. apply in_or_app. left.
      apply in_map_iff. exists r. now split. }
  split; [lia|]. split.
  - intros y Hy Hyrange. apply in_app_or in Hy as [Hy|Hy].
    + specialize (Hleft y Hy). lia.
    + apply in_app_or in Hy as [Hy|Hy].
      * apply in_map_iff in Hy as [z [<- Hz]].
        pose proof (Hgap z Hz ltac:(lia)). lia.
      * specialize (Hright y Hy). lia.
  - rewrite (Hread x Hx). lia.
Qed.
Lemma bird_erase_run_gap_lift__wall_completion : forall width gap alive t,
  clos_refl_trans (list Z) (BirdErase width gap) alive t ->
  forall m j i full left right, width=i-j-1 ->
  (0 <= j /\ j < i <= m+1) ->
  (forall y, In y alive -> 1 <= y <= width) ->
  (forall y, In y left -> 1 <= y <= j) ->
  (forall y, In y right -> i <= y <= m) ->
  (j=0 \/ In j left) -> (i=m+1 \/ In i right) ->
  (forall y, In y alive ->
    Znth (y+j-1) full 0 = Znth (y-1) gap 0+j) ->
  clos_refl_trans (list Z) (BirdErase m full)
    (left ++ map (fun y => y+j) alive ++ right)
    (left ++ map (fun y => y+j) t ++ right).
Proof.
  intros width gap alive t Hrun.
  induction Hrun as [s t [x [Hx ->]]|s|s t u Hst IHst Htu IHtu];
    intros m j i full left right Hwidth Hrange Hbounds Hleft Hright Hj Hi Hread.
  - pose proof Hx as Hxcopy. destruct Hxcopy as [Hxin _].
    pose proof (Hbounds x Hxin) as Hxbound.
    apply rt_step. exists (x+j). split.
    + eapply bird_erasable_gap_lift__wall_completion; try eassumption.
      * intros y Hy. specialize (Hbounds y Hy). lia.
      * now rewrite <- Hwidth.
    + rewrite !remove_app.
      rewrite (notin_remove Z.eq_dec left (x+j)).
      2: { intros Hy. specialize (Hleft (x+j) Hy). lia. }
      rewrite (notin_remove Z.eq_dec right (x+j)).
      2: { intros Hy. specialize (Hright (x+j) Hy). lia. }
      rewrite <- (bird_map_remove__wall_completion (fun y : Z => y+j) s x
        ltac:(intros u v Huv; change (u+j=v+j) in Huv; lia)).
      reflexivity.
  - apply rt_refl.
  - eapply rt_trans.
    + eapply IHst; eassumption.
    + eapply IHtu; try eassumption.
      * intros y Hy. apply Hbounds.
        eapply bird_erase_run_incl__wall_completion; eassumption.
      * intros y Hy. apply Hread.
        eapply bird_erase_run_incl__wall_completion; eassumption.
Qed.
Lemma bird_terminal_glue_real__wall_completion : forall i j pre full left,
  0 <= j < i -> (j=0 \/ In j left) ->
  (forall y, In y left -> 1 <= y <= j) ->
  (forall x, ~ BirdErasable j pre left x) ->
  (forall y, In y left -> Znth (y-1) pre 0 = Znth (y-1) full 0) ->
  (j=0 \/ Znth (j-1) full 0 <= j \/ i <= Znth (j-1) full 0) ->
  (i < Znth (i-1) full 0 \/ Znth (i-1) full 0 <= j) ->
  forall x, ~ BirdErasable i full (left++[i]) x.
Proof.
  intros i j pre full left Hji Hj Hbounds Hterm Hread Hleft Hright x Herase.
  pose proof Herase as Hcopy.
  destruct Hcopy as [Hxin [l [r [Hl [Hr [Hlr [Hgap Hmem]]]]]]].
  assert (Hiin : In i (left++[i])).
  { apply in_or_app. right. now left. }
  assert (Hallbounds : forall y, In y (left++[i]) -> 1 <= y <= i).
  { intros y Hy. apply in_app_or in Hy as [Hy|[<-|[]]]; [|lia].
    specialize (Hbounds y Hy). lia. }
  apply in_app_or in Hxin as [Hxin|[Exi|[]]].
  - pose proof (Hbounds x Hxin) as Hxbound.
    destruct (Z_lt_ge_dec x j) as [Hxj|Hxj].
    + assert (Hjin : In j (left++[i])).
      { destruct Hj as [Hj|Hj]; [lia|]. apply in_or_app. now left. }
      pose proof (bird_erasable_prefix__wall_completion i full (left++[i])
        j x ltac:(lia) Hjin Herase Hxj) as Hprefix.
      assert (Hfilter : filter (fun y => y <=? j) (left++[i]) = left).
      { rewrite filter_app, bird_filter_all__wall_completion.
        - simpl. assert (Htest : (i <=? j)=false) by (apply Z.leb_gt; lia).
          rewrite Htest. apply app_nil_r.
        - intros y Hy. apply Z.leb_le. specialize (Hbounds y Hy). lia. }
      rewrite Hfilter in Hprefix. apply (Hterm x).
      apply (proj1 (bird_erasable_read_ext__wall_completion j full pre left
        ltac:(intros y Hy; symmetry; now apply Hread) x)). exact Hprefix.
    + assert (Exj : x=j) by lia. subst x.
      assert (Eri : r=i).
      { assert (Hri : r <= i).
        { destruct (Z_le_gt_dec r i); [assumption|].
          pose proof (Hgap i Hiin ltac:(lia)). lia. }
        destruct Hr as [Hr|Hr]; [lia|].
        apply in_app_or in Hr as [Hr|[<-|[]]]; [|reflexivity].
        specialize (Hbounds r Hr). lia. }
      assert (Hlleft : l=0 \/ In l left).
      { destruct Hl as [Hl|Hl]; [now left|].
        apply in_app_or in Hl as [Hl|[Hli|[]]]; [now right|lia]. }
      assert (Hmemj : Znth (j-1) full 0 <= j).
      { destruct Hleft as [Hj0|[Hmemj|Hmemi]]; [lia|exact Hmemj|lia]. }
      apply (Hterm j). split; [exact Hxin|]. exists l,(j+1).
      split; [exact Hlleft|]. split; [now left|]. split; [lia|]. split.
      * intros y Hy Hyrange. apply Hgap; [apply in_or_app; now left|lia].
      * rewrite Hread by exact Hxin. lia.
  - subst x.
    assert (Elj : l=j).
    { assert (Hlj : l <= j).
      { destruct Hl as [->|Hl]; [lia|].
        apply in_app_or in Hl as [Hl|[Hli|[]]]; [|lia].
        specialize (Hbounds l Hl). lia. }
      destruct Hj as [Hj0|Hjin].
      - assert (0 <= l).
        { destruct Hl as [->|Hl]; [lia|]. specialize (Hallbounds l Hl). lia. }
        lia.
      - destruct (Z_le_gt_dec j l); [lia|].
        assert (Hjinfull : In j (left++[i])) by (apply in_or_app; now left).
        pose proof (Hgap j Hjinfull ltac:(lia)). lia. }
    assert (Er : r=i+1).
    { destruct Hr as [Hr|Hr]; [exact Hr|]. specialize (Hallbounds r Hr). lia. }
    destruct Hright; lia.
Qed.
Lemma bird_terminal_glue_sentinel__wall_completion : forall m j pre full left,
  0 <= j <= m -> (j=0 \/ In j left) ->
  (forall y, In y left -> 1 <= y <= j) ->
  (forall x, ~ BirdErasable j pre left x) ->
  (forall y, In y left -> Znth (y-1) pre 0 = Znth (y-1) full 0) ->
  (j=0 \/ Znth (j-1) full 0 <= j \/ m+1 <= Znth (j-1) full 0) ->
  forall x, ~ BirdErasable m full left x.
Proof.
  intros m j pre full left Hjm Hj Hbounds Hterm Hread Hleft x Herase.
  pose proof Herase as Hcopy.
  destruct Hcopy as [Hxin [l [r [Hl [Hr [Hlr [Hgap Hmem]]]]]]].
  pose proof (Hbounds x Hxin) as Hxbound.
  destruct (Z_lt_ge_dec x j) as [Hxj|Hxj].
  - assert (Hjin : In j left) by (destruct Hj as [Hj|Hj]; [lia|exact Hj]).
    pose proof (bird_erasable_prefix__wall_completion m full left j x
      Hjm Hjin Herase Hxj) as Hprefix.
    rewrite bird_filter_all__wall_completion in Hprefix.
    2: { intros y Hy. apply Z.leb_le. specialize (Hbounds y Hy). lia. }
    apply (Hterm x).
    apply (proj1 (bird_erasable_read_ext__wall_completion j full pre left
      ltac:(intros y Hy; symmetry; now apply Hread) x)). exact Hprefix.
  - assert (Exj : x=j) by lia. subst x.
    assert (Er : r=m+1).
    { destruct Hr as [Hr|Hr]; [exact Hr|]. specialize (Hbounds r Hr). lia. }
    assert (Hmemj : Znth (j-1) full 0 <= j).
    { destruct Hleft as [Hj0|[Hmemj|Hmemm]]; [lia|exact Hmemj|lia]. }
    apply (Hterm j). split; [exact Hxin|]. exists l,(j+1).
    split; [exact Hl|]. split; [now left|]. split; [lia|]. split.
    + intros y Hy Hyrange. apply Hgap; [exact Hy|lia].
    + rewrite Hread by exact Hxin. lia.
Qed.
Lemma bird_Znth_app_left__wall_completion : forall l r k,
  0 <= k < Zlength l -> Znth k (l++r) 0 = Znth k l 0.
Proof.
  intros l r k Hk. unfold Znth. apply app_nth1.
  rewrite Zlength_correct in Hk. lia.
Qed.
Lemma bird_Znth_app_right__wall_completion : forall l r k,
  Zlength l <= k -> Znth k (l++r) 0 = Znth (k-Zlength l) r 0.
Proof.
  intros l r k Hk. unfold Znth. rewrite app_nth2.
  - f_equal. pose proof (Zlength_correct l). pose proof (Zlength_nonneg l). lia.
  - rewrite Zlength_correct in Hk. lia.
Qed.
Lemma bird_concat_gap_read__wall_completion : forall pre gap right j width x,
  Zlength pre=j -> Zlength gap=width -> 1 <= x <= width ->
  Znth (x+j-1) (pre ++ map (fun y => y+j) gap ++ right) 0 =
    Znth (x-1) gap 0+j.
Proof.
  intros pre gap right j width x Hpre Hgap Hx.
  rewrite bird_Znth_app_right__wall_completion by lia.
  rewrite Hpre. replace (x+j-1-j) with (x-1) by lia.
  rewrite bird_Znth_app_left__wall_completion.
  - apply bird_Znth_map__wall_completion. lia.
  - rewrite bird_Zlength_map__wall_completion. lia.
Qed.
Lemma bird_concat_endpoint_read__wall_completion : forall pre gap j width v,
  Zlength pre=j -> Zlength gap=width ->
  Znth (j+width) (pre ++ map (fun y => y+j) gap ++ [v]) 0 = v.
Proof.
  intros pre gap j width v Hpre Hgap.
  pose proof (Zlength_nonneg pre). pose proof (Zlength_nonneg gap).
  rewrite bird_Znth_app_right__wall_completion by lia.
  rewrite Hpre. replace (j+width-j) with width by lia.
  rewrite bird_Znth_app_right__wall_completion.
  - rewrite bird_Zlength_map__wall_completion, Hgap, Z.sub_diag. reflexivity.
  - rewrite bird_Zlength_map__wall_completion. lia.
Qed.
Lemma bird_concat_values__wall_completion : forall n j width pre gap right,
  0 <= j -> j+width <= n ->
  Forall (fun x => 0 <= x < n+1) pre ->
  Forall (fun x => 1 <= x < width+1) gap ->
  Forall (fun x => 0 <= x < n+1) right ->
  Forall (fun x => 0 <= x < n+1)
    (pre ++ map (fun y => y+j) gap ++ right).
Proof.
  intros n j width pre gap right Hj Hn Hpre Hgap Hright.
  apply Forall_app. split; [exact Hpre|].
  apply Forall_app. split; [|exact Hright].
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [y [<- Hy]].
  apply Forall_forall with (x:=y) in Hgap; [lia|exact Hy].
Qed.
Lemma bird_map_Zrange_aux_add__wall_completion : forall len lo j,
  map (fun x => x+j) (Zrange_aux lo len) = Zrange_aux (lo+j) len.
Proof.
  induction len as [|len IH]; intros lo j; [reflexivity|].
  simpl. f_equal. rewrite IH.
  replace (lo+1+j) with (lo+j+1) by lia. reflexivity.
Qed.
Lemma bird_map_Zrange_add__wall_completion : forall lo hi j,
  map (fun x => x+j) (Zrange lo hi) = Zrange (lo+j) (hi+j).
Proof.
  intros lo hi j. unfold Zrange.
  rewrite bird_map_Zrange_aux_add__wall_completion.
  replace (hi+j-(lo+j)) with (hi-lo) by lia. reflexivity.
Qed.
Lemma bird_Zrange_singleton__wall_completion : forall i, Zrange i (i+1) = [i].
Proof.
  intros i. unfold Zrange. replace (i+1-i) with 1 by lia. reflexivity.
Qed.
Lemma bird_Zrange_wall_split__wall_completion : forall i j,
  0 <= j < i -> Zrange 1 (i+1) =
    Zrange 1 (j+1) ++ map (fun x => x+j) (Zrange 1 (i-j)) ++ [i].
Proof.
  intros i j Hji. rewrite bird_map_Zrange_add__wall_completion.
  replace (1+j) with (j+1) by lia. replace (i-j+j) with i by lia.
  rewrite (bird_Zrange_split__wall_completion 1 (j+1) (i+1)) by lia.
  rewrite (bird_Zrange_split__wall_completion (j+1) i (i+1)) by lia.
  now rewrite bird_Zrange_singleton__wall_completion.
Qed.
Lemma bird_wall_predecessor_join__wall_completion : forall a n i j pre gap,
  1 <= i <= n -> 0 <= j < i -> Zlength pre=j ->
  (j=0 \/ BirdWallPrefix a n j pre) -> Zlength gap=i-j-1 ->
  clos_refl_trans (list Z) (BirdErase (i-j-1) gap)
    (Zrange 1 ((i-j-1)+1)) [] ->
  BirdWallCompatible a n j i ->
  BirdWallPrefix a n i (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]) /\
  exists alive,
    clos_refl_trans (list Z)
      (BirdErase i (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]))
      (Zrange 1 (i+1)) alive /\
    (forall x, ~ BirdErasable i
      (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]) alive x) /\
    (j=0 \/ In j alive) /\
    (forall x, In x alive -> x < i -> x <= j).
Proof.
  intros a n i j pre gap Hi Hji Hpre Hwall Hgap Hgaprun Hcompat.
  assert (Hprefixdata : exists left,
    clos_refl_trans (list Z) (BirdErase j pre) (Zrange 1 (j+1)) left /\
    (forall x, ~ BirdErasable j pre left x) /\
    (forall x, In x left -> Znth (x-1) pre 0=Znth x a 0) /\
    (j=0 \/ In j left)).
  { destruct Hwall as [Hj0|Hwall].
    - assert (Epre : pre=[]).
      { apply length_zero_iff_nil. rewrite Zlength_correct in Hpre. lia. }
      subst pre j. exists []. split; [apply rt_refl|].
      split; [intros x [Hx _]; exact Hx|]. split; [intros x []|now left].
    - unfold BirdWallPrefix in Hwall. rewrite Z.min_l in Hwall by lia.
      destruct Hwall as [left [Hrun [Hterm [Hmemory Hsurvive]]]].
      exists left. split; [exact Hrun|]. split; [exact Hterm|].
      split; [exact Hmemory|]. right. apply Hsurvive. lia. }
  destruct Hprefixdata as [left [Hprerun [Hpreterm [Hprememory Hjwall]]]].
  assert (Hleftbounds : forall x, In x left -> 1 <= x <= j).
  { eapply bird_erase_run_bounds__wall_completion; [lia|exact Hprerun]. }
  assert (Hreadpre : forall x, In x left -> Znth (x-1) pre 0 =
    Znth (x-1) (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]) 0).
  { intros x Hx. symmetry. apply bird_Znth_app_left__wall_completion.
    specialize (Hleftbounds x Hx). lia. }
  assert (Hrightbounds : forall x,
    In x (map (fun y => y+j) (Zrange 1 (i-j)) ++ [i]) -> j < x <= i).
  { intros x Hx. apply in_app_or in Hx as [Hx|[<-|[]]]; [|lia].
    apply in_map_iff in Hx as [y [<- Hy]]. apply In_Zrange in Hy. lia. }
  assert (Hstage : clos_refl_trans (list Z)
    (BirdErase i (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]))
    (Zrange 1 (i+1))
    (left ++ map (fun x => x+j) (Zrange 1 (i-j)) ++ [i])).
  { rewrite (bird_Zrange_wall_split__wall_completion i j Hji).
    destruct (Z.eq_dec j 0) as [Hj0|Hj0].
    - assert (Eleft : left=[]).
      { destruct left as [|x xs]; [reflexivity|].
        pose proof (Hleftbounds x (or_introl eq_refl)). exfalso. lia. }
      rewrite Hj0, Eleft. apply rt_refl.
    - eapply bird_erase_run_prefix_lift__wall_completion; [exact Hprerun| | | | |].
      + lia.
      + destruct Hjwall as [Hjwall|Hjwall]; [lia|exact Hjwall].
      + intros x Hx. apply In_Zrange in Hx. lia.
      + exact Hrightbounds.
      + intros x Hx. symmetry. apply bird_Znth_app_left__wall_completion.
        apply In_Zrange in Hx. lia. }
  assert (Hfullrun : clos_refl_trans (list Z)
    (BirdErase i (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]))
    (Zrange 1 (i+1)) (left++[i])).
  { pose proof (bird_erase_run_gap_lift__wall_completion (i-j-1) gap
      (Zrange 1 ((i-j-1)+1)) [] Hgaprun i j i
      (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]) left [i]
      eq_refl ltac:(lia) ltac:(intros x Hx; apply In_Zrange in Hx; lia)
      Hleftbounds ltac:(intros x [<-|[]]; lia) Hjwall
      (or_intror (or_introl eq_refl))
      ltac:(intros x Hx; apply bird_concat_gap_read__wall_completion with (width:=i-j-1);
        [exact Hpre|exact Hgap|apply In_Zrange in Hx; lia])) as Hlift.
    replace (Zrange 1 ((i-j-1)+1)) with (Zrange 1 (i-j)) in Hlift
      by (f_equal; lia).
    eapply rt_trans; [exact Hstage|exact Hlift]. }
  assert (Hendpoint :
    Znth (i-1) (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]) 0=Znth i a 0).
  { replace (i-1) with (j+(i-j-1)) by lia.
    now apply bird_concat_endpoint_read__wall_completion. }
  assert (Hleftfull : j=0 \/
    Znth (j-1) (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]) 0 <= j \/
    i <= Znth (j-1) (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]) 0).
  { destruct Hcompat as [Hlc Hrc]. destruct (Z.eq_dec j 0) as [Hj0|Hj0]; [now left|].
    assert (Hjin : In j left) by (destruct Hjwall as [Hjwall|Hjwall]; [lia|exact Hjwall]).
    rewrite <- (Hreadpre j Hjin), (Hprememory j Hjin). exact Hlc. }
  assert (Hrightfull :
    i < Znth (i-1) (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]) 0 \/
    Znth (i-1) (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]) 0 <= j).
  { rewrite Hendpoint. destruct Hcompat as [Hlc Hrc].
    destruct Hrc as [Hni|Hrc]; [lia|exact Hrc]. }
  assert (Hfullterm : forall x, ~ BirdErasable i
    (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]) (left++[i]) x).
  { eapply bird_terminal_glue_real__wall_completion; eassumption. }
  split.
  - unfold BirdWallPrefix. rewrite Z.min_l by lia. exists (left++[i]).
    split; [exact Hfullrun|]. split; [exact Hfullterm|]. split.
    + intros x Hx. apply in_app_or in Hx as [Hx|[<-|[]]].
      * rewrite <- (Hreadpre x Hx). now apply Hprememory.
      * exact Hendpoint.
    + intros _. apply in_or_app. right. now left.
  - exists (left++[i]). split; [exact Hfullrun|]. split; [exact Hfullterm|].
    split.
    + destruct Hjwall as [Hj0|Hjin]; [now left|right]. apply in_or_app. now left.
    + intros x Hx Hxi. apply in_app_or in Hx as [Hx|[<-|[]]]; [|lia].
      specialize (Hleftbounds x Hx). lia.
Qed.
Lemma bird_wall_sentinel_cut__wall_completion : forall a n b,
  1 <= n -> Zlength b=n -> Forall (fun x => 0 <= x < n+1) b ->
  BirdWallPrefix a n (n+1) b ->
  exists j,
    0 <= j <= n /\ BirdWallCompatible a n j (n+1) /\
    Zlength (sublist 0 j b)=j /\
    Forall (fun x => 0 <= x < n+1) (sublist 0 j b) /\
    (j=0 \/ BirdWallPrefix a n j (sublist 0 j b)) /\
    Zlength (map (fun v => v-j) (sublist j n b))=n-j /\
    Forall (fun x => 1 <= x < (n-j)+1)
      (map (fun v => v-j) (sublist j n b)) /\
    clos_refl_trans (list Z)
      (BirdErase (n-j) (map (fun v => v-j) (sublist j n b)))
      (Zrange 1 ((n-j)+1)) [] /\
    b=sublist 0 j b ++ map (fun v => v+j)
      (map (fun v => v-j) (sublist j n b)).
Proof.
  intros a n b Hn Hlen Hvalues Hwall.
  unfold BirdWallPrefix in Hwall. rewrite Z.min_r in Hwall by lia.
  destruct Hwall as [alive [Hrun [Hterm [Hmemory Hsurvive]]]].
  assert (Hbounds : forall x, In x alive -> 1 <= x <= n).
  { eapply bird_erase_run_bounds__wall_completion; [lia|exact Hrun]. }
  destruct (bird_predecessor_exists__wall_completion alive (n+1) ltac:(lia)
    ltac:(intros x Hx; specialize (Hbounds x Hx); lia))
    as [j [Hj [Hjbound Hmax]]].
  assert (Hnogap : forall x, In x alive -> ~ (j < x < n+1)).
  { intros x Hx Hxrange. pose proof (Hmax x Hx ltac:(lia)). lia. }
  assert (Hcompat : BirdWallCompatible a n j (n+1)).
  { unfold BirdWallCompatible. split; [|left; lia].
    destruct (bird_wall_left_compatible__wall_completion
      n b alive j (n+1) Hbounds Hterm Hj ltac:(lia) (or_introl eq_refl) Hnogap)
      as [Hj0|[Hmem|Hmem]].
    - now left.
    - destruct Hj as [Hj0|Hjin]; [now left|].
      right. left. now rewrite <- (Hmemory j Hjin).
    - destruct Hj as [Hj0|Hjin]; [now left|].
      right. right. now rewrite <- (Hmemory j Hjin). }
  assert (Hprefix : j=0 \/ BirdWallPrefix a n j (sublist 0 j b)).
  { destruct Hj as [Hj0|Hjin]; [now left|right].
    eapply (bird_terminal_interval_cut__wall_completion a n (n+1) b alive j).
    - rewrite Z.min_r by lia. lia.
    - rewrite Z.min_r by lia. pose proof (Hbounds j Hjin). lia.
    - rewrite Z.min_r by lia. exact Hrun.
    - rewrite Z.min_r by lia. exact Hterm.
    - exact Hmemory.
    - exact Hjin. }
  pose proof (bird_complete_gap_cut__wall_completion n b alive j (n+1) Hlen
    ltac:(lia) Hrun Hj (or_introl eq_refl) Hnogap) as Hgapdata.
  replace (n+1-j-1) with (n-j) in Hgapdata by lia.
  replace (n+1-1) with n in Hgapdata by lia.
  destruct Hgapdata as [Hgaplen [Hgapvalues Hgaprun]].
  assert (Hrestore : map (fun v => v+j)
      (map (fun v => v-j) (sublist j n b)) = sublist j n b).
  { rewrite map_map. transitivity (map (fun v : Z => v) (sublist j n b)).
    - apply map_ext. intros v. lia.
    - apply map_id. }
  pose proof (sublist_split 0 n j b ltac:(lia) ltac:(lia)) as Hsplit.
  rewrite (sublist_self b n ltac:(lia)) in Hsplit.
  exists j. split; [lia|]. split; [exact Hcompat|].
  split; [rewrite Zlength_sublist by lia; lia|].
  split; [now apply bird_Forall_sublist__wall_completion|].
  split; [exact Hprefix|]. split; [exact Hgaplen|].
  split; [exact Hgapvalues|]. split; [exact Hgaprun|].
  now rewrite Hrestore.
Qed.
Lemma bird_terminal_predecessor_unique__wall_completion : forall m b start s t i j k,
  0 <= j < i -> 0 <= k < i ->
  clos_refl_trans (list Z) (BirdErase m b) start s ->
  clos_refl_trans (list Z) (BirdErase m b) start t ->
  (forall x, ~ BirdErasable m b s x) ->
  (forall x, ~ BirdErasable m b t x) ->
  (j=0 \/ In j s) -> (k=0 \/ In k t) ->
  (forall x, In x s -> x < i -> x <= j) ->
  (forall x, In x t -> x < i -> x <= k) -> j=k.
Proof.
  intros m b start s t i j k Hj Hk Hs Ht Hterms Htermt Hjin Hkin Hmaxj Hmaxk.
  pose proof (bird_terminal_unique__wall_completion m b start s t Hs Ht Hterms Htermt)
    as Est. subst t.
  assert (Hjk : j <= k).
  { destruct Hjin as [->|Hjin]; [lia|]. apply Hmaxk; [exact Hjin|lia]. }
  assert (Hkj : k <= j).
  { destruct Hkin as [->|Hkin]; [lia|]. apply Hmaxj; [exact Hkin|lia]. }
  lia.
Qed.
Lemma bird_wall_prefix_data__wall_completion : forall a n j pre,
  0 <= j <= n -> Zlength pre=j -> (j=0 \/ BirdWallPrefix a n j pre) ->
  exists left,
    clos_refl_trans (list Z) (BirdErase j pre) (Zrange 1 (j+1)) left /\
    (forall x, ~ BirdErasable j pre left x) /\
    (forall x, In x left -> Znth (x-1) pre 0=Znth x a 0) /\
    (j=0 \/ In j left).
Proof.
  intros a n j pre Hj Hlen [Hj0|Hwall].
  - assert (Epre : pre=[]).
    { apply length_zero_iff_nil. rewrite Zlength_correct in Hlen. lia. }
    subst pre j. exists []. split; [apply rt_refl|].
    split; [intros x [Hx _]; exact Hx|]. split; [intros x []|now left].
  - unfold BirdWallPrefix in Hwall. rewrite Z.min_l in Hwall by lia.
    destruct Hwall as [left [Hrun [Hterm [Hmemory Hsurvive]]]].
    exists left. split; [exact Hrun|]. split; [exact Hterm|].
    split; [exact Hmemory|]. right. apply Hsurvive. lia.
Qed.
Lemma bird_Zrange_sentinel_split__wall_completion : forall n j,
  0 <= j <= n -> Zrange 1 (n+1) =
    Zrange 1 (j+1) ++ map (fun x => x+j) (Zrange 1 (n-j+1)).
Proof.
  intros n j Hj. rewrite bird_map_Zrange_add__wall_completion.
  replace (1+j) with (j+1) by lia. replace (n-j+1+j) with (n+1) by lia.
  apply bird_Zrange_split__wall_completion. lia.
Qed.
Lemma bird_wall_sentinel_join__wall_completion : forall a n j pre gap,
  1 <= n -> 0 <= j <= n -> Zlength pre=j ->
  (j=0 \/ BirdWallPrefix a n j pre) -> Zlength gap=n-j ->
  clos_refl_trans (list Z) (BirdErase (n-j) gap) (Zrange 1 ((n-j)+1)) [] ->
  BirdWallCompatible a n j (n+1) ->
  BirdWallPrefix a n (n+1) (pre ++ map (fun x => x+j) gap) /\
  exists alive,
    clos_refl_trans (list Z) (BirdErase n (pre ++ map (fun x => x+j) gap))
      (Zrange 1 (n+1)) alive /\
    (forall x, ~ BirdErasable n (pre ++ map (fun x => x+j) gap) alive x) /\
    (j=0 \/ In j alive) /\
    (forall x, In x alive -> x < n+1 -> x <= j).
Proof.
  intros a n j pre gap Hn Hj Hpre Hwall Hgap Hgaprun Hcompat.
  destruct (bird_wall_prefix_data__wall_completion a n j pre Hj Hpre Hwall)
    as [left [Hprerun [Hpreterm [Hprememory Hjwall]]]].
  assert (Hleftbounds : forall x, In x left -> 1 <= x <= j).
  { eapply bird_erase_run_bounds__wall_completion; [lia|exact Hprerun]. }
  assert (Hreadpre : forall x, In x left -> Znth (x-1) pre 0 =
    Znth (x-1) (pre ++ map (fun x => x+j) gap) 0).
  { intros x Hx. symmetry. apply bird_Znth_app_left__wall_completion.
    specialize (Hleftbounds x Hx). lia. }
  assert (Hrightbounds : forall x,
    In x (map (fun y => y+j) (Zrange 1 (n-j+1))) -> j < x <= n).
  { intros x Hx. apply in_map_iff in Hx as [y [<- Hy]].
    apply In_Zrange in Hy. lia. }
  assert (Hstage : clos_refl_trans (list Z)
    (BirdErase n (pre ++ map (fun x => x+j) gap)) (Zrange 1 (n+1))
    (left ++ map (fun x => x+j) (Zrange 1 (n-j+1)))).
  { rewrite (bird_Zrange_sentinel_split__wall_completion n j Hj).
    destruct (Z.eq_dec j 0) as [Hj0|Hj0].
    - assert (Eleft : left=[]).
      { destruct left as [|x xs]; [reflexivity|].
        pose proof (Hleftbounds x (or_introl eq_refl)). exfalso. lia. }
      rewrite Hj0, Eleft. apply rt_refl.
    - eapply bird_erase_run_prefix_lift__wall_completion; [exact Hprerun| | | | |].
      + lia.
      + destruct Hjwall as [Hjwall|Hjwall]; [lia|exact Hjwall].
      + intros x Hx. apply In_Zrange in Hx. lia.
      + exact Hrightbounds.
      + intros x Hx. symmetry. apply bird_Znth_app_left__wall_completion.
        apply In_Zrange in Hx. lia. }
  assert (Hgapread : forall x, In x (Zrange 1 (n-j+1)) ->
    Znth (x+j-1) (pre ++ map (fun x => x+j) gap) 0=Znth (x-1) gap 0+j).
  { intros x Hx. apply In_Zrange in Hx.
    pose proof (bird_concat_gap_read__wall_completion pre gap [] j (n-j) x
      Hpre Hgap ltac:(lia)) as Hread. rewrite app_nil_r in Hread. exact Hread. }
  pose proof (bird_erase_run_gap_lift__wall_completion (n-j) gap
    (Zrange 1 (n-j+1)) [] Hgaprun n j (n+1)
    (pre ++ map (fun x => x+j) gap) left [] ltac:(lia) ltac:(lia)
    ltac:(intros x Hx; apply In_Zrange in Hx; lia) Hleftbounds
    ltac:(intros x []) Hjwall (or_introl eq_refl) Hgapread) as Hlift.
  cbn [map] in Hlift. rewrite !app_nil_r in Hlift.
  assert (Hfullrun : clos_refl_trans (list Z)
    (BirdErase n (pre ++ map (fun x => x+j) gap)) (Zrange 1 (n+1)) left).
  { eapply rt_trans; eassumption. }
  assert (Hleftfull : j=0 \/ Znth (j-1) (pre ++ map (fun x => x+j) gap) 0<=j \/
    n+1<=Znth (j-1) (pre ++ map (fun x => x+j) gap) 0).
  { destruct Hcompat as [Hlc Hrc]. destruct (Z.eq_dec j 0) as [Hj0|Hj0]; [now left|].
    assert (Hjin : In j left) by (destruct Hjwall as [Hjwall|Hjwall]; [lia|exact Hjwall]).
    rewrite <- (Hreadpre j Hjin), (Hprememory j Hjin). exact Hlc. }
  assert (Hfullterm : forall x, ~ BirdErasable n
    (pre ++ map (fun x => x+j) gap) left x).
  { eapply bird_terminal_glue_sentinel__wall_completion; eassumption. }
  split.
  - unfold BirdWallPrefix. rewrite Z.min_r by lia. exists left.
    split; [exact Hfullrun|]. split; [exact Hfullterm|]. split.
    + intros x Hx. rewrite <- (Hreadpre x Hx). now apply Hprememory.
    + intros; lia.
  - exists left. split; [exact Hfullrun|]. split; [exact Hfullterm|].
    split; [exact Hjwall|]. intros x Hx _. specialize (Hleftbounds x Hx). lia.
Qed.
Lemma bird_sum_singleton__wall_completion : forall (A : Type) (P : A -> Prop)
  (FP : Finite P) (x : A) (f : A -> Z),
  P x -> (forall y, P y -> y=x) -> @Sum.sum A P FP f=f x.
Proof.
  intros A P FP x f Hx Honly.
  pose proof (proj1 (@enum_ok A P FP x) Hx) as Hxin.
  pose proof (@enum_nodup A P FP) as Hnd.
  destruct (@enum A P FP) as [|a l] eqn:Eenum; [contradiction|].
  assert (Ea : a=x).
  { apply Honly. apply (proj2 (@enum_ok A P FP a)). rewrite Eenum. now left. }
  assert (El : l=[]).
  { destruct l as [|y ys]; [reflexivity|].
    inversion Hnd as [|? ? Hnot Htail].
    assert (Ey : y=x).
    { apply Honly. apply (proj2 (@enum_ok A P FP y)). rewrite Eenum. right. now left. }
    subst a y. exfalso. apply Hnot. now left. }
  unfold Sum.sum. rewrite Eenum, Ea, El. simpl. lia.
Qed.
Lemma bird_sum_mod_normalize__wall_completion : forall (A : Type) (P : A -> Prop)
  (FP : Finite P) (f : A -> Z),
  @Sum.sum A P FP (fun x => f x mod 1000000007) mod 1000000007 =
    @Sum.sum A P FP f mod 1000000007.
Proof.
  intros A P FP f. unfold Sum.sum.
  induction (@enum A P FP) as [|a l IH]; [reflexivity|].
  cbn [fold_right].
  rewrite (Z.add_mod (f a mod 1000000007)
    (fold_right (fun x z => f x mod 1000000007+z) 0 l) 1000000007)
    by discriminate.
  rewrite (Z.add_mod (f a) (fold_right (fun x z => f x+z) 0 l) 1000000007)
    by discriminate.
  rewrite Z.mod_mod by discriminate. now rewrite IH.
Qed.
Lemma bird_sum_mod_ext__wall_completion : forall (A : Type) (P : A -> Prop)
  (FP : Finite P) (f g : A -> Z),
  (forall x, P x -> f x mod 1000000007=g x mod 1000000007) ->
  @Sum.sum A P FP f mod 1000000007=@Sum.sum A P FP g mod 1000000007.
Proof.
  intros A P FP f g Hfg.
  rewrite <- (bird_sum_mod_normalize__wall_completion A P FP f).
  rewrite <- (bird_sum_mod_normalize__wall_completion A P FP g).
  f_equal. now apply sum_ext.
Qed.
Lemma bird_fold_flat_map_sum__wall_completion : forall (A B : Type)
  (family : A -> list B) (w : B -> Z) l,
  fold_right (fun x z => w x+z) 0 (flat_map family l) =
    fold_right (fun x z => fold_right (fun y t => w y+t) 0 (family x)+z) 0 l.
Proof.
  intros A B family w l. induction l as [|a l IH]; [reflexivity|].
  cbn [flat_map fold_right].
  rewrite fold_right_app. rewrite IH.
  induction (family a) as [|b bs IHbs]; simpl; [reflexivity|].
  rewrite IHbs. ring.
Qed.
Lemma bird_NoDup_family_enum__wall_completion : forall (D : Type)
  (family : Z -> list D) l,
  NoDup l -> (forall j, In j l -> NoDup (family j)) ->
  NoDup (flat_map (fun j => map (fun d => (j,d)) (family j)) l).
Proof.
  intros D family l Hnd. induction Hnd as [|j l Hnot Hnd IH]; intros Hfamily.
  - constructor.
  - simpl. apply NoDup_app.
    + apply Injective_map_NoDup_in.
      * intros x y Hx Hy Hxy. now inversion Hxy.
      * apply Hfamily. now left.
    + apply IH. intros k Hk. apply Hfamily. now right.
    + intros [k d] Hinhead Hintail.
      apply in_map_iff in Hinhead as [e [Epair He]]. inversion Epair; subst k d.
      apply in_flat_map in Hintail as [k [Hk Hin]].
      apply in_map_iff in Hin as [d [Epair' Hd]]. inversion Epair'; subst k.
      contradiction.
Qed.
Lemma bird_sum_disjoint_family__wall_completion : forall (C D : Type)
  (R : C -> Prop) (FR : Finite R) (J : Z -> Prop) (FJ : Finite J)
  (P : Z -> D -> Prop) (FP : forall j, Finite (P j))
  (encode : Z -> D -> C) (w : C -> Z),
  (forall j d, J j -> P j d -> R (encode j d)) ->
  (forall j k d e, J j -> J k -> P j d -> P k e ->
    encode j d=encode k e -> j=k /\ d=e) ->
  (forall c, R c -> exists j d, J j /\ P j d /\ encode j d=c) ->
  @Sum.sum C R FR w = @Sum.sum Z J FJ
    (fun j => @Sum.sum D (P j) (FP j) (fun d => w (encode j d))).
Proof.
  intros C D R FR J FJ P FP encode w Hmap Hinj Hsurj.
  assert (Hok : forall q : Z*D,
    (J (fst q) /\ P (fst q) (snd q)) <->
      In q (flat_map (fun j => map (fun d => (j,d)) (@enum D (P j) (FP j)))
        (@enum Z J FJ))).
  { intros [j d]. simpl. rewrite in_flat_map. split.
    - intros [Hj Hd]. exists j. split.
      + now apply (proj1 (@enum_ok Z J FJ j)).
      + apply in_map_iff. exists d. split; [reflexivity|].
        now apply (proj1 (@enum_ok D (P j) (FP j) d)).
    - intros [k [Hk Hpair]]. apply in_map_iff in Hpair as [e [Epair He]].
      inversion Epair; subst k e. split.
      + now apply (proj2 (@enum_ok Z J FJ j)).
      + now apply (proj2 (@enum_ok D (P j) (FP j) d)). }
  assert (Hnd : NoDup
    (flat_map (fun j => map (fun d => (j,d)) (@enum D (P j) (FP j)))
      (@enum Z J FJ))).
  { apply bird_NoDup_family_enum__wall_completion; [apply enum_nodup|].
    intros j Hj. apply enum_nodup. }
  pose (Fpack := ({| enum := flat_map
        (fun j => map (fun d => (j,d)) (@enum D (P j) (FP j))) (@enum Z J FJ);
       enum_ok := Hok; enum_nodup := Hnd |} :
    Finite (fun q : Z*D => J (fst q) /\ P (fst q) (snd q)))).
  transitivity (@Sum.sum (Z*D)
    (fun q => J (fst q) /\ P (fst q) (snd q)) Fpack
    (fun q => w (encode (fst q) (snd q)))).
  - apply bird_sum_bijection__wall_completion.
    + intros [j d] [Hj Hd]. now apply Hmap.
    + intros [j d] [k e] [Hj Hd] [Hk He] Heq. simpl in *.
      destruct (Hinj j k d e Hj Hk Hd He Heq) as [-> ->]. reflexivity.
    + intros c Hc. destruct (Hsurj c Hc) as [j [d [Hj [Hd Heq]]]].
      exists (j,d). split; [now split|exact Heq].
  - unfold Sum.sum.
    change (fold_right (fun q : Z*D => fun z => w (encode (fst q) (snd q))+z) 0
      (flat_map (fun j => map (fun d => (j,d)) (@enum D (P j) (FP j))) (@enum Z J FJ)) =
      fold_right (fun j z =>
        fold_right (fun d t => w (encode j d)+t) 0 (@enum D (P j) (FP j))+z)
        0 (@enum Z J FJ)).
    rewrite (bird_fold_flat_map_sum__wall_completion Z (Z*D)
      (fun j => map (fun d => (j,d)) (@enum D (P j) (FP j)))
      (fun q => w (encode (fst q) (snd q))) (@enum Z J FJ)).
    generalize (@enum Z J FJ). intros indices.
    induction indices as [|j l IH]; [reflexivity|].
    cbn [fold_right]. rewrite bird_fold_map_sum__wall_completion.
    cbn [fst snd]. rewrite IH.
    all: reflexivity.
Qed.
Lemma bird_fold_sum_app__wall_completion : forall (A : Type) (w : A -> Z) l r,
  fold_right (fun x z => w x+z) 0 (l++r) =
    fold_right (fun x z => w x+z) 0 l + fold_right (fun x z => w x+z) 0 r.
Proof.
  intros A w l r. induction l as [|a l IH]; simpl; [reflexivity|].
  rewrite IH. ring.
Qed.
Lemma bird_sum_cartesian__wall_completion : forall (A B : Type)
  (P : A -> Prop) (Q : B -> Prop) (FP : Finite P) (FQ : Finite Q)
  (w : A*B -> Z),
  @Sum.sum (A*B) (fun q => P (fst q) /\ Q (snd q))
    (@Finite_prod A B P Q FP FQ) w =
  @Sum.sum A P FP (fun a => @Sum.sum B Q FQ (fun b => w (a,b))).
Proof.
  intros A B P Q FP FQ w. unfold Sum.sum.
  change (fold_right (fun q z => w q+z) 0
    (list_prod (@enum A P FP) (@enum B Q FQ)) =
    fold_right (fun a z =>
      fold_right (fun b t => w (a,b)+t) 0 (@enum B Q FQ)+z) 0 (@enum A P FP)).
  induction (@enum A P FP) as [|a l IH]; [reflexivity|].
  cbn [list_prod fold_right].
  rewrite bird_fold_sum_app__wall_completion, bird_fold_map_sum__wall_completion, IH.
  reflexivity.
Qed.
Lemma bird_prefix_sum_weight__wall_completion : forall a n p j,
  0 <= j <= n ->
  Sum.sum
    (fun pre : list Z =>
      (Zlength pre=j /\ Forall (fun x => 0 <= x < n+1) pre) /\
      (j=0 \/ BirdWallPrefix a n j pre))
    (BirdNormalizedWeight p) mod 1000000007 = BirdWallWeight a n p j.
Proof.
  intros a n p j Hj. destruct (Z.eq_dec j 0) as [Hj0|Hj0].
  - subst j. unfold BirdWallWeight. rewrite Z.eqb_refl.
    erewrite bird_sum_singleton__wall_completion with (x:=(@nil Z)).
    + unfold BirdNormalizedWeight. rewrite Zlength_nil.
      change (BirdPower p 0 mod 1000000007=1).
      rewrite bird_power_zero__wall_completion. reflexivity.
    + split; [split; [reflexivity|constructor]|now left].
    + intros pre [[Hlen Hvalues] Hwall]. apply length_zero_iff_nil.
      rewrite Zlength_correct in Hlen. lia.
  - unfold BirdWallWeight.
    assert (Htest : (j =? 0)=false) by (apply Z.eqb_neq; exact Hj0).
    rewrite Htest, Z.min_l by lia. f_equal.
    eapply bird_sum_bijection__wall_completion with (f:=fun b : list Z => b).
    + intros pre [Hvalid Hwall]. split; [exact Hvalid|now right].
    + intros pre other Hpre Hother Heq. exact Heq.
    + intros pre [Hvalid [Hjzero|Hwall]]; [contradiction|].
      exists pre. split; [now split|reflexivity].
Qed.
Lemma bird_complete_sum_weight__wall_completion : forall p width,
  0 <= width ->
  Sum.sum
    (fun gap : list Z =>
      (Zlength gap=width /\ Forall (fun x => 1 <= x < width+1) gap) /\
      clos_refl_trans (list Z) (BirdErase width gap) (Zrange 1 (width+1)) [])
    (BirdNormalizedWeight p) mod 1000000007 = BirdCompleteWeight p width.
Proof.
  intros p width Hwidth. destruct (Z.eq_dec width 0) as [Hw0|Hw0].
  - subst width. unfold BirdCompleteWeight. rewrite Z.eqb_refl.
    erewrite bird_sum_singleton__wall_completion with (x:=(@nil Z)).
    + unfold BirdNormalizedWeight. rewrite Zlength_nil.
      change (BirdPower p 0 mod 1000000007=1).
      rewrite bird_power_zero__wall_completion. reflexivity.
    + split; [split; [reflexivity|constructor]|apply rt_refl].
    + intros gap [[Hlen Hvalues] Hrun]. apply length_zero_iff_nil.
      rewrite Zlength_correct in Hlen. lia.
  - unfold BirdCompleteWeight.
    assert (Htest : (width =? 0)=false) by (apply Z.eqb_neq; exact Hw0).
    now rewrite Htest.
Qed.
Lemma bird_map_injective__wall_completion : forall (A B : Type) (f : A -> B),
  (forall x y, f x=f y -> x=y) ->
  forall l r, map f l=map f r -> l=r.
Proof.
  intros A B f Hinj l. induction l as [|a l IH]; intros [|b r] Heq;
    simpl in Heq; try discriminate; [reflexivity|].
  injection Heq as Hab Htail.
  assert (a=b) by (now apply Hinj). subst b.
  f_equal. now apply IH.
Qed.
Lemma bird_concat_parts_unique__wall_completion : forall j pre other gap gap' right,
  Zlength pre=j -> Zlength other=j ->
  pre ++ map (fun x => x+j) gap ++ right =
    other ++ map (fun x => x+j) gap' ++ right ->
  pre=other /\ gap=gap'.
Proof.
  intros j pre other gap gap' right Hpre Hother Heq.
  assert (Hcut1 : sublist 0 j (pre ++ map (fun x => x+j) gap ++ right)=pre).
  { rewrite <- Hpre. apply sublist_app_exact1. }
  assert (Hcut2 : sublist 0 j (other ++ map (fun x => x+j) gap' ++ right)=other).
  { rewrite <- Hother. apply sublist_app_exact1. }
  pose proof (f_equal (fun b : list Z => sublist 0 j b) Heq) as Hprefix.
  cbn beta in Hprefix.
  rewrite Hcut1, Hcut2 in Hprefix. split; [exact Hprefix|].
  subst other. apply app_inv_head in Heq. apply app_inv_tail in Heq.
  eapply bird_map_injective__wall_completion with (f:=fun x : Z => x+j);
    [|exact Heq].
  intros x y Hxy. change (x+j=y+j) in Hxy. lia.
Qed.
Lemma bird_wall_predecessor_partition__wall_completion : forall a n i,
  1 <= i <= n -> 0 <= Znth i a 0 <= n -> forall b,
  ((Zlength b=i /\ Forall (fun x => 0 <= x < n+1) b) /\ BirdWallPrefix a n i b)
  <-> exists j pre gap,
    (0 <= j < i /\ BirdWallCompatible a n j i) /\
    ((Zlength pre=j /\ Forall (fun x => 0 <= x < n+1) pre) /\
      (j=0 \/ BirdWallPrefix a n j pre)) /\
    ((Zlength gap=i-j-1 /\ Forall (fun x => 1 <= x < (i-j-1)+1) gap) /\
      clos_refl_trans (list Z) (BirdErase (i-j-1) gap)
        (Zrange 1 ((i-j-1)+1)) []) /\
    b=pre ++ map (fun x => x+j) gap ++ [Znth i a 0].
Proof.
  intros a n i Hi Hai b. split.
  - intros [[Hlen Hvalues] Hwall].
    destruct (bird_wall_predecessor_cut__wall_completion a n i b Hi Hlen Hvalues Hwall)
      as [j [Hji [Hcomp [Hprelen [Hprevalues [Hprewall
        [Hgaplen [Hgapvalues [Hgaprun Hrestore]]]]]]]]].
    exists j, (sublist 0 j b), (map (fun x => x-j) (sublist j (i-1) b)).
    split; [now split|]. split.
    + split; [now split|exact Hprewall].
    + split; [split; [now split|exact Hgaprun]|exact Hrestore].
  - intros [j [pre [gap [[Hji Hcomp] [[[Hprelen Hprevalues] Hprewall]
      [[[Hgaplen Hgapvalues] Hgaprun] ->]]]]]].
    split.
    + split.
      * rewrite !Zlength_app, bird_Zlength_map__wall_completion,
          Zlength_cons, Zlength_nil, Hprelen, Hgaplen. lia.
      * eapply bird_concat_values__wall_completion with (width:=i-j-1);
          try eassumption; try lia.
        constructor; [lia|constructor].
    + exact (proj1 (bird_wall_predecessor_join__wall_completion a n i j pre gap
        Hi Hji Hprelen Hprewall Hgaplen Hgaprun Hcomp)).
Qed.
Lemma bird_wall_predecessor_injective__wall_completion : forall a n i j k pre gap other gap',
  1 <= i <= n -> 0 <= j < i -> 0 <= k < i ->
  Zlength pre=j -> Zlength other=k ->
  (j=0 \/ BirdWallPrefix a n j pre) -> (k=0 \/ BirdWallPrefix a n k other) ->
  Zlength gap=i-j-1 -> Zlength gap'=i-k-1 ->
  clos_refl_trans (list Z) (BirdErase (i-j-1) gap) (Zrange 1 ((i-j-1)+1)) [] ->
  clos_refl_trans (list Z) (BirdErase (i-k-1) gap') (Zrange 1 ((i-k-1)+1)) [] ->
  BirdWallCompatible a n j i -> BirdWallCompatible a n k i ->
  pre ++ map (fun x => x+j) gap ++ [Znth i a 0] =
    other ++ map (fun x => x+k) gap' ++ [Znth i a 0] ->
  j=k /\ pre=other /\ gap=gap'.
Proof.
  intros a n i j k pre gap other gap' Hi Hj Hk Hpre Hother Hwall Hwall'
    Hgap Hgap' Hrun Hrun' Hcomp Hcomp' Heq.
  destruct (proj2 (bird_wall_predecessor_join__wall_completion a n i j pre gap
    Hi Hj Hpre Hwall Hgap Hrun Hcomp)) as [s [Hs [Hterms [Hjin Hmaxj]]]].
  destruct (proj2 (bird_wall_predecessor_join__wall_completion a n i k other gap'
    Hi Hk Hother Hwall' Hgap' Hrun' Hcomp')) as [t [Ht [Htermt [Hkin Hmaxk]]]].
  rewrite <- Heq in Ht, Htermt.
  assert (Ejk : j=k).
  { exact (bird_terminal_predecessor_unique__wall_completion i
      (pre ++ map (fun x => x+j) gap ++ [Znth i a 0])
      (Zrange 1 (i+1)) s t i j k Hj Hk Hs Ht Hterms Htermt Hjin Hkin Hmaxj Hmaxk). }
  split; [exact Ejk|]. rewrite <- Ejk in Hother, Heq.
  eapply bird_concat_parts_unique__wall_completion; eassumption.
Qed.
Lemma bird_sum_tensor_mod__wall_completion : forall (A B : Type)
  (P : A -> Prop) (Q : B -> Prop) (FP : Finite P) (FQ : Finite Q)
  (f : A -> Z) (g : B -> Z) c,
  @Sum.sum A P FP (fun x => @Sum.sum B Q FQ
    (fun y => (f x*g y*c) mod 1000000007)) mod 1000000007 =
  ((@Sum.sum A P FP f mod 1000000007) *
    (@Sum.sum B Q FQ g mod 1000000007) * c) mod 1000000007.
Proof.
  intros A B P Q FP FQ f g c.
  transitivity (@Sum.sum A P FP
    (fun x => @Sum.sum B Q FQ (fun y => f x*g y*c)) mod 1000000007).
  - apply bird_sum_mod_ext__wall_completion. intros x Hx.
    apply bird_sum_mod_normalize__wall_completion.
  - assert (Hraw : @Sum.sum A P FP
      (fun x => @Sum.sum B Q FQ (fun y => f x*g y*c)) =
      @Sum.sum A P FP f * @Sum.sum B Q FQ g * c).
    { transitivity (@Sum.sum A P FP
        (fun x => @Sum.sum B Q FQ (fun y => f x*g y)*c)).
      - apply sum_ext. intros x Hx. apply sum_factor_r.
      - rewrite sum_factor_r, bird_sum_product__wall_completion. reflexivity. }
    rewrite Hraw.
    rewrite <- (Z.mul_mod_idemp_l
      (@Sum.sum A P FP f * @Sum.sum B Q FQ g) c 1000000007) by discriminate.
    rewrite (Z.mul_mod (@Sum.sum A P FP f) (@Sum.sum B Q FQ g) 1000000007)
      by discriminate.
    apply Z.mul_mod_idemp_l. discriminate.
Qed.
Lemma bird_wall_real_sum_partition__wall_completion : forall a n p i,
  1 <= i <= n -> 0 <= Znth i a 0 <= n ->
  Sum.sum
    (fun b : list Z => (Zlength b=i /\ Forall (fun x => 0 <= x < n+1) b) /\
      BirdWallPrefix a n i b) (BirdNormalizedWeight p) =
  Sum.sum (fun j => 0 <= j < i /\ BirdWallCompatible a n j i)
    (fun j => Sum.sum
      (fun pre : list Z => (Zlength pre=j /\ Forall (fun x => 0 <= x < n+1) pre) /\
        (j=0 \/ BirdWallPrefix a n j pre))
      (fun pre => Sum.sum
        (fun gap : list Z =>
          (Zlength gap=i-j-1 /\ Forall (fun x => 1 <= x < (i-j-1)+1) gap) /\
          clos_refl_trans (list Z) (BirdErase (i-j-1) gap)
            (Zrange 1 ((i-j-1)+1)) [])
        (fun gap => BirdNormalizedWeight p
          (pre ++ map (fun x => x+j) gap ++ [Znth i a 0])))).
Proof.
  intros a n p i Hi Hai.
  transitivity (Sum.sum (fun j => 0 <= j < i /\ BirdWallCompatible a n j i)
    (fun j => @Sum.sum (list Z*list Z)
      (fun pair : list Z*list Z =>
        ((Zlength (fst pair)=j /\ Forall (fun x => 0 <= x < n+1) (fst pair)) /\
          (j=0 \/ BirdWallPrefix a n j (fst pair))) /\
        ((Zlength (snd pair)=i-j-1 /\
          Forall (fun x => 1 <= x < (i-j-1)+1) (snd pair)) /\
          clos_refl_trans (list Z) (BirdErase (i-j-1) (snd pair))
            (Zrange 1 ((i-j-1)+1)) []))
      (@Finite_prod (list Z) (list Z)
        (fun pre => (Zlength pre=j /\ Forall (fun x => 0 <= x < n+1) pre) /\
          (j=0 \/ BirdWallPrefix a n j pre))
        (fun gap => (Zlength gap=i-j-1 /\
          Forall (fun x => 1 <= x < (i-j-1)+1) gap) /\
          clos_refl_trans (list Z) (BirdErase (i-j-1) gap)
            (Zrange 1 ((i-j-1)+1)) [])
        ltac:(typeclasses eauto) ltac:(typeclasses eauto))
      (fun pair => BirdNormalizedWeight p
        (fst pair ++ map (fun x => x+j) (snd pair) ++ [Znth i a 0])))).
  - eapply bird_sum_disjoint_family__wall_completion with
      (encode:=fun j pair => fst pair ++ map (fun x => x+j) (snd pair) ++ [Znth i a 0]).
    + intros j [pre gap] Hj [Hpre Hgap]. simpl in *.
      apply (proj2 (bird_wall_predecessor_partition__wall_completion a n i Hi Hai _)).
      exists j,pre,gap. split; [exact Hj|]. split; [exact Hpre|].
      split; [exact Hgap|reflexivity].
    + intros j k [pre gap] [other gap'] [Hj Hcomp] [Hk Hcomp']
        [[[Hpre Hprevalues] Hwall] [[Hgap Hgapvalues] Hrun]]
        [[[Hother Hothervalues] Hwall'] [[Hgap' Hgapvalues'] Hrun']] Heq.
      simpl in *.
      destruct (bird_wall_predecessor_injective__wall_completion a n i j k pre gap other gap'
        Hi Hj Hk Hpre Hother Hwall Hwall' Hgap Hgap' Hrun Hrun' Hcomp Hcomp' Heq)
        as [Ejk [Epre Egap]]. split; [exact Ejk|]. now subst other gap'.
    + intros b Hb.
      destruct (proj1 (bird_wall_predecessor_partition__wall_completion a n i Hi Hai b) Hb)
        as [j [pre [gap [Hj [Hpre [Hgap Hencode]]]]]].
      exists j,(pre,gap). split; [exact Hj|]. split; [now split|].
      symmetry. exact Hencode.
  - apply sum_ext. intros j Hj. apply bird_sum_cartesian__wall_completion.
Qed.
Lemma bird_wall_predecessor_contribution__wall_completion : forall a n p i j,
  1 <= i <= n -> 1 <= p <= 1000000006 -> 0 <= j < i ->
  Sum.sum
    (fun pre : list Z => (Zlength pre=j /\ Forall (fun x => 0 <= x < n+1) pre) /\
      (j=0 \/ BirdWallPrefix a n j pre))
    (fun pre => Sum.sum
      (fun gap : list Z =>
        (Zlength gap=i-j-1 /\ Forall (fun x => 1 <= x < (i-j-1)+1) gap) /\
        clos_refl_trans (list Z) (BirdErase (i-j-1) gap)
          (Zrange 1 ((i-j-1)+1)) [])
      (fun gap => BirdNormalizedWeight p
        (pre ++ map (fun x => x+j) gap ++ [Znth i a 0]))) mod 1000000007 =
  (BirdWallWeight a n p j * BirdCompleteWeight p (i-j-1) *
    BirdPower p (Znth i a 0-i)) mod 1000000007.
Proof.
  intros a n p i j Hi Hp Hj.
  transitivity (Sum.sum
    (fun pre : list Z => (Zlength pre=j /\ Forall (fun x => 0 <= x < n+1) pre) /\
      (j=0 \/ BirdWallPrefix a n j pre))
    (fun pre => Sum.sum
      (fun gap : list Z =>
        (Zlength gap=i-j-1 /\ Forall (fun x => 1 <= x < (i-j-1)+1) gap) /\
        clos_refl_trans (list Z) (BirdErase (i-j-1) gap)
          (Zrange 1 ((i-j-1)+1)) [])
      (fun gap => (BirdNormalizedWeight p pre * BirdNormalizedWeight p gap *
        BirdPower p (Znth i a 0-i)) mod 1000000007)) mod 1000000007).
  - f_equal. apply sum_ext. intros pre [[Hpre Hprevalues] Hwall].
    apply sum_ext. intros gap [[Hgap Hgapvalues] Hrun].
    pose proof (bird_real_weight_factor__wall_completion p pre gap j (i-j-1)
      (Znth i a 0) Hp Hpre Hgap) as Hfactor.
    replace (j+(i-j-1)+1) with i in Hfactor by lia. exact Hfactor.
  - rewrite bird_sum_tensor_mod__wall_completion.
    rewrite bird_prefix_sum_weight__wall_completion by lia.
    rewrite bird_complete_sum_weight__wall_completion by lia.
    reflexivity.
Qed.
Lemma bird_wall_weight_real__wall_completion : forall a n p i,
  1 <= i <= n -> 1 <= p <= 1000000006 -> 0 <= Znth i a 0 <= n ->
  BirdWallWeight a n p i =
    (BirdWallPartial a n p i i * BirdPower p (Znth i a 0-i)) mod 1000000007.
Proof.
  intros a n p i Hi Hp Hai.
  unfold BirdWallWeight at 1.
  assert (Htest : (i =? 0)=false) by (apply Z.eqb_neq; lia).
  rewrite Htest, Z.min_l by lia.
  rewrite (bird_wall_real_sum_partition__wall_completion a n p i Hi Hai).
  transitivity (Sum.sum (fun j => 0 <= j < i /\ BirdWallCompatible a n j i)
    (fun j => BirdWallWeight a n p j * BirdCompleteWeight p (i-j-1) *
      BirdPower p (Znth i a 0-i)) mod 1000000007).
  - apply bird_sum_mod_ext__wall_completion. intros j [Hj Hcomp].
    now apply bird_wall_predecessor_contribution__wall_completion.
  - rewrite sum_factor_r. unfold BirdWallPartial.
    symmetry. apply Z.mul_mod_idemp_l. discriminate.
Qed.
Lemma bird_sum_pair_mod__wall_completion : forall (A B : Type)
  (P : A -> Prop) (Q : B -> Prop) (FP : Finite P) (FQ : Finite Q)
  (f : A -> Z) (g : B -> Z),
  @Sum.sum A P FP (fun x => @Sum.sum B Q FQ
    (fun y => (f x*g y) mod 1000000007)) mod 1000000007 =
  ((@Sum.sum A P FP f mod 1000000007) *
    (@Sum.sum B Q FQ g mod 1000000007)) mod 1000000007.
Proof.
  intros A B P Q FP FQ f g.
  transitivity (@Sum.sum A P FP
    (fun x => @Sum.sum B Q FQ (fun y => f x*g y)) mod 1000000007).
  - apply bird_sum_mod_ext__wall_completion. intros x Hx.
    apply bird_sum_mod_normalize__wall_completion.
  - rewrite bird_sum_product__wall_completion. apply Z.mul_mod. discriminate.
Qed.
Lemma bird_wall_sentinel_partition__wall_completion : forall a n,
  1 <= n -> forall b,
  ((Zlength b=n /\ Forall (fun x => 0 <= x < n+1) b) /\ BirdWallPrefix a n (n+1) b)
  <-> exists j pre gap,
    (0 <= j < n+1 /\ BirdWallCompatible a n j (n+1)) /\
    ((Zlength pre=j /\ Forall (fun x => 0 <= x < n+1) pre) /\
      (j=0 \/ BirdWallPrefix a n j pre)) /\
    ((Zlength gap=n-j /\ Forall (fun x => 1 <= x < (n-j)+1) gap) /\
      clos_refl_trans (list Z) (BirdErase (n-j) gap) (Zrange 1 ((n-j)+1)) []) /\
    b=pre ++ map (fun x => x+j) gap.
Proof.
  intros a n Hn b. split.
  - intros [[Hlen Hvalues] Hwall].
    destruct (bird_wall_sentinel_cut__wall_completion a n b Hn Hlen Hvalues Hwall)
      as [j [Hj [Hcomp [Hprelen [Hprevalues [Hprewall
        [Hgaplen [Hgapvalues [Hgaprun Hrestore]]]]]]]]].
    exists j,(sublist 0 j b),(map (fun x => x-j) (sublist j n b)).
    split; [split; [lia|exact Hcomp]|]. split.
    + split; [now split|exact Hprewall].
    + split; [split; [now split|exact Hgaprun]|exact Hrestore].
  - intros [j [pre [gap [[Hj Hcomp] [[[Hprelen Hprevalues] Hprewall]
      [[[Hgaplen Hgapvalues] Hgaprun] ->]]]]]].
    split.
    + split.
      * rewrite Zlength_app, bird_Zlength_map__wall_completion, Hprelen, Hgaplen. lia.
      * pose proof (bird_concat_values__wall_completion n j (n-j) pre gap []
          ltac:(lia) ltac:(lia) Hprevalues Hgapvalues (Forall_nil _)) as Hvalues.
        now rewrite app_nil_r in Hvalues.
    + exact (proj1 (bird_wall_sentinel_join__wall_completion a n j pre gap
        Hn ltac:(lia) Hprelen Hprewall Hgaplen Hgaprun Hcomp)).
Qed.
Lemma bird_wall_sentinel_injective__wall_completion : forall a n j k pre gap other gap',
  1 <= n -> 0 <= j <= n -> 0 <= k <= n ->
  Zlength pre=j -> Zlength other=k ->
  (j=0 \/ BirdWallPrefix a n j pre) -> (k=0 \/ BirdWallPrefix a n k other) ->
  Zlength gap=n-j -> Zlength gap'=n-k ->
  clos_refl_trans (list Z) (BirdErase (n-j) gap) (Zrange 1 ((n-j)+1)) [] ->
  clos_refl_trans (list Z) (BirdErase (n-k) gap') (Zrange 1 ((n-k)+1)) [] ->
  BirdWallCompatible a n j (n+1) -> BirdWallCompatible a n k (n+1) ->
  pre ++ map (fun x => x+j) gap = other ++ map (fun x => x+k) gap' ->
  j=k /\ pre=other /\ gap=gap'.
Proof.
  intros a n j k pre gap other gap' Hn Hj Hk Hpre Hother Hwall Hwall'
    Hgap Hgap' Hrun Hrun' Hcomp Hcomp' Heq.
  destruct (proj2 (bird_wall_sentinel_join__wall_completion a n j pre gap
    Hn Hj Hpre Hwall Hgap Hrun Hcomp)) as [s [Hs [Hterms [Hjin Hmaxj]]]].
  destruct (proj2 (bird_wall_sentinel_join__wall_completion a n k other gap'
    Hn Hk Hother Hwall' Hgap' Hrun' Hcomp')) as [t [Ht [Htermt [Hkin Hmaxk]]]].
  rewrite <- Heq in Ht, Htermt.
  assert (Ejk : j=k).
  { eapply (bird_terminal_predecessor_unique__wall_completion n
      (pre ++ map (fun x => x+j) gap) (Zrange 1 (n+1)) s t (n+1) j k);
      try eassumption; lia. }
  split; [exact Ejk|]. rewrite <- Ejk in Hother, Heq.
  apply (bird_concat_parts_unique__wall_completion j pre other gap gap' [] Hpre Hother).
  now rewrite !app_nil_r.
Qed.
Lemma bird_wall_sentinel_sum_partition__wall_completion : forall a n p,
  1 <= n ->
  Sum.sum
    (fun b : list Z => (Zlength b=n /\ Forall (fun x => 0 <= x < n+1) b) /\
      BirdWallPrefix a n (n+1) b) (BirdNormalizedWeight p) =
  Sum.sum (fun j => 0 <= j < n+1 /\ BirdWallCompatible a n j (n+1))
    (fun j => Sum.sum
      (fun pre : list Z => (Zlength pre=j /\ Forall (fun x => 0 <= x < n+1) pre) /\
        (j=0 \/ BirdWallPrefix a n j pre))
      (fun pre => Sum.sum
        (fun gap : list Z =>
          (Zlength gap=n-j /\ Forall (fun x => 1 <= x < (n-j)+1) gap) /\
          clos_refl_trans (list Z) (BirdErase (n-j) gap) (Zrange 1 ((n-j)+1)) [])
        (fun gap => BirdNormalizedWeight p (pre ++ map (fun x => x+j) gap)))).
Proof.
  intros a n p Hn.
  transitivity (Sum.sum (fun j => 0 <= j < n+1 /\ BirdWallCompatible a n j (n+1))
    (fun j => @Sum.sum (list Z*list Z)
      (fun pair : list Z*list Z =>
        ((Zlength (fst pair)=j /\ Forall (fun x => 0 <= x < n+1) (fst pair)) /\
          (j=0 \/ BirdWallPrefix a n j (fst pair))) /\
        ((Zlength (snd pair)=n-j /\ Forall (fun x => 1 <= x < (n-j)+1) (snd pair)) /\
          clos_refl_trans (list Z) (BirdErase (n-j) (snd pair))
            (Zrange 1 ((n-j)+1)) []))
      (@Finite_prod (list Z) (list Z)
        (fun pre => (Zlength pre=j /\ Forall (fun x => 0 <= x < n+1) pre) /\
          (j=0 \/ BirdWallPrefix a n j pre))
        (fun gap => (Zlength gap=n-j /\ Forall (fun x => 1 <= x < (n-j)+1) gap) /\
          clos_refl_trans (list Z) (BirdErase (n-j) gap) (Zrange 1 ((n-j)+1)) [])
        ltac:(typeclasses eauto) ltac:(typeclasses eauto))
      (fun pair => BirdNormalizedWeight p (fst pair ++ map (fun x => x+j) (snd pair))))).
  - eapply bird_sum_disjoint_family__wall_completion with
      (encode:=fun j pair => fst pair ++ map (fun x => x+j) (snd pair)).
    + intros j [pre gap] Hj [Hpre Hgap]. simpl in *.
      apply (proj2 (bird_wall_sentinel_partition__wall_completion a n Hn _)).
      exists j,pre,gap. split; [exact Hj|]. split; [exact Hpre|].
      split; [exact Hgap|reflexivity].
    + intros j k [pre gap] [other gap'] [Hj Hcomp] [Hk Hcomp']
        [[[Hpre Hprevalues] Hwall] [[Hgap Hgapvalues] Hrun]]
        [[[Hother Hothervalues] Hwall'] [[Hgap' Hgapvalues'] Hrun']] Heq.
      simpl in *.
      destruct (bird_wall_sentinel_injective__wall_completion a n j k pre gap other gap'
        Hn ltac:(lia) ltac:(lia) Hpre Hother Hwall Hwall' Hgap Hgap' Hrun Hrun'
        Hcomp Hcomp' Heq) as [Ejk [Epre Egap]].
      split; [exact Ejk|]. now subst other gap'.
    + intros b Hb.
      destruct (proj1 (bird_wall_sentinel_partition__wall_completion a n Hn b) Hb)
        as [j [pre [gap [Hj [Hpre [Hgap Hencode]]]]]].
      exists j,(pre,gap). split; [exact Hj|]. split; [now split|].
      symmetry. exact Hencode.
  - apply sum_ext. intros j Hj. apply bird_sum_cartesian__wall_completion.
Qed.
Lemma bird_wall_sentinel_contribution__wall_completion : forall a n p j,
  1 <= n -> 1 <= p <= 1000000006 -> 0 <= j <= n ->
  Sum.sum
    (fun pre : list Z => (Zlength pre=j /\ Forall (fun x => 0 <= x < n+1) pre) /\
      (j=0 \/ BirdWallPrefix a n j pre))
    (fun pre => Sum.sum
      (fun gap : list Z =>
        (Zlength gap=n-j /\ Forall (fun x => 1 <= x < (n-j)+1) gap) /\
        clos_refl_trans (list Z) (BirdErase (n-j) gap) (Zrange 1 ((n-j)+1)) [])
      (fun gap => BirdNormalizedWeight p (pre ++ map (fun x => x+j) gap)))
    mod 1000000007 = (BirdWallWeight a n p j * BirdCompleteWeight p (n-j)) mod 1000000007.
Proof.
  intros a n p j Hn Hp Hj.
  transitivity (Sum.sum
    (fun pre : list Z => (Zlength pre=j /\ Forall (fun x => 0 <= x < n+1) pre) /\
      (j=0 \/ BirdWallPrefix a n j pre))
    (fun pre => Sum.sum
      (fun gap : list Z =>
        (Zlength gap=n-j /\ Forall (fun x => 1 <= x < (n-j)+1) gap) /\
        clos_refl_trans (list Z) (BirdErase (n-j) gap) (Zrange 1 ((n-j)+1)) [])
      (fun gap => (BirdNormalizedWeight p pre * BirdNormalizedWeight p gap)
        mod 1000000007)) mod 1000000007).
  - f_equal. apply sum_ext. intros pre [[Hpre Hprevalues] Hwall].
    apply sum_ext. intros gap [[Hgap Hgapvalues] Hrun].
    now apply bird_sentinel_weight_factor__wall_completion with (j:=j) (m:=n-j).
  - rewrite bird_sum_pair_mod__wall_completion.
    rewrite bird_prefix_sum_weight__wall_completion by exact Hj.
    rewrite bird_complete_sum_weight__wall_completion by lia.
    reflexivity.
Qed.
Lemma bird_wall_weight_sentinel__wall_completion : forall a n p,
  1 <= n -> 1 <= p <= 1000000006 ->
  BirdWallWeight a n p (n+1) = BirdWallPartial a n p (n+1) (n+1).
Proof.
  intros a n p Hn Hp. unfold BirdWallWeight.
  assert (Htest : (n+1 =? 0)=false) by (apply Z.eqb_neq; lia).
  rewrite Htest, Z.min_r by lia.
  rewrite (bird_wall_sentinel_sum_partition__wall_completion a n p Hn).
  transitivity (Sum.sum
    (fun j => 0 <= j < n+1 /\ BirdWallCompatible a n j (n+1))
    (fun j => BirdWallWeight a n p j * BirdCompleteWeight p (n-j)) mod 1000000007).
  - apply bird_sum_mod_ext__wall_completion. intros j [Hj Hcomp].
    apply bird_wall_sentinel_contribution__wall_completion; try assumption; lia.
  - unfold BirdWallPartial. f_equal. apply sum_ext. intros j Hj.
    replace (n+1-j-1) with (n-j) by lia. reflexivity.
Qed.
Lemma bird_erase_subset__singing_result : forall n b u v,
  BirdErase n b u v -> incl v u.
Proof.
  intros n b u v [i [_ ->]] j Hj.
  apply in_remove in Hj. tauto.
Qed.
Lemma bird_erase_closure_subset__singing_result : forall n b u v,
  clos_refl_trans _ (BirdErase n b) u v -> incl v u.
Proof.
  intros n b u v H. induction H.
  - now apply bird_erase_subset__singing_result in H.
  - apply incl_refl.
  - intros j Hj. apply IHclos_refl_trans1, IHclos_refl_trans2, Hj.
Qed.
Lemma bird_terminal_exists__singing_result : forall n b u,
  exists v, clos_refl_trans _ (BirdErase n b) u v /\
    (forall i, ~ BirdErasable n b v i).
Proof.
  intros n b.
  assert (Haux : forall k u, (List.length u <= k)%nat ->
    exists v, clos_refl_trans _ (BirdErase n b) u v /\
      (forall i, ~ BirdErasable n b v i)).
  { induction k as [|k IH]; intros u Hu.
    - destruct u; [|cbn in Hu; lia].
      exists (@nil Z). split; [apply rt_refl|].
      intros i [Hi _]. exact Hi.
    - destruct (classic (exists i, BirdErasable n b u i)) as [[i Hi]|Hnone].
      + assert (Hin : In i u) by exact (proj1 Hi).
        assert (Hlen : (List.length (remove Z.eq_dec i u) <= k)%nat).
        { pose proof (remove_length_lt Z.eq_dec u i Hin). lia. }
        destruct (IH _ Hlen) as [v [Huv Hterminal]].
        exists v. split; [|exact Hterminal].
        eapply rt_trans; [apply rt_step; exists i; split; [exact Hi|reflexivity]|exact Huv].
      + exists u. split; [apply rt_refl|]. intros i Hi. apply Hnone. now exists i. }
  intros u. apply (Haux (List.length u) u). lia.
Qed.
Lemma bird_neighbors__singing_result : forall n alive i,
  0 <= n -> Forall (fun j => 1 <= j <= n) alive -> 1 <= i <= n ->
  exists l r,
    0 <= l /\ r <= n+1 /\
    (l = 0 \/ In l alive) /\ (r = n+1 \/ In r alive) /\
    l < i < r /\ (forall j, In j alive -> l < j < r -> j = i).
Proof.
  intros n alive i Hn Hall Hi. induction Hall as [|x xs Hx Hall IH].
  - exists 0, (n+1). simpl. intuition lia.
  - destruct IH as [l [r [Hl [Hr [Hlin [Hrin [Hir Hbetween]]]]]]].
    destruct (Z_lt_dec x i) as [Hxi|Hxi].
    + destruct (Z_lt_dec l x) as [Hlx|Hlx].
      * exists x, r. repeat split; try lia; try (cbn [List.In]; tauto).
        intros j [Heq|Hj] Hjbound; [lia|apply Hbetween; auto; lia].
      * exists l, r. repeat split; try lia; try (cbn [List.In]; tauto).
        intros j [Heq|Hj] Hjbound; [lia|now apply Hbetween].
    + destruct (Z_lt_dec i x) as [Hix|Hix].
      * destruct (Z_lt_dec x r) as [Hxr|Hxr].
        -- exists l, x. repeat split; try lia; try (cbn [List.In]; tauto).
           intros j [Heq|Hj] Hjbound; [lia|apply Hbetween; auto; lia].
        -- exists l, r. repeat split; try lia; try (cbn [List.In]; tauto).
           intros j [Heq|Hj] Hjbound; [lia|now apply Hbetween].
      * exists l, r. repeat split; try lia; try (cbn [List.In]; tauto).
        intros j [Heq|Hj] Hjbound; [lia|now apply Hbetween].
Qed.
Lemma bird_closest__singing_result : forall alive lo hi x,
  (exists i, In i alive /\ lo <= i <= hi) ->
  exists i, In i alive /\ lo <= i <= hi /\
    forall j, In j alive -> lo <= j <= hi -> Z.abs (i-x) <= Z.abs (j-x).
Proof.
  induction alive as [|a alive IH]; intros lo hi x Hex.
  - destruct Hex as [i [Hi _]]. exact (False_ind _ Hi).
  - destruct (classic (exists i, In i alive /\ lo <= i <= hi)) as [Htail|Htail].
    + destruct (IH lo hi x Htail) as [i [Hi [Hib Hmin]]].
      destruct (Z_le_dec lo a); destruct (Z_le_dec a hi).
      * destruct (Z_le_dec (Z.abs (a-x)) (Z.abs (i-x))).
        -- exists a. repeat split; try (simpl; tauto); try lia.
           intros j [->|Hj] Hjrange; [lia|]. specialize (Hmin j Hj Hjrange). lia.
        -- exists i. repeat split; try (simpl; tauto); try lia.
           intros j [->|Hj] Hjrange; [lia|now apply Hmin].
      * exists i. repeat split; try (simpl; tauto); try lia.
        intros j [->|Hj] Hjrange; [lia|now apply Hmin].
      * exists i. repeat split; try (simpl; tauto); try lia.
        intros j [->|Hj] Hjrange; [lia|now apply Hmin].
      * exfalso. lia.
    + destruct Hex as [i [[<-|Hi] Hib]].
      * exists a. repeat split; try (simpl; tauto); try lia.
        intros j [->|Hj] Hjrange; [lia|]. exfalso. apply Htail. now exists j.
      * exfalso. apply Htail. now exists i.
Qed.
Lemma bird_terminal_singing_backward__singing_result : forall n b alive a c,
  0 <= n -> Forall (fun j => 1 <= j <= n) alive ->
  (forall j, ~ BirdErasable n b alive j) ->
  BirdSinging n a c ->
  (forall j, In j alive -> Znth (j-1) c 0 = Znth (j-1) b 0) ->
  forall j, In j alive -> Znth (j-1) a 0 = Znth (j-1) b 0.
Proof.
  intros n b alive a c Hn Hbounded Hterminal
    [lo [x [hi [Hlox [Hxhi [Ha [Hc Hsong]]]]]]] Hmatch.
  assert (Hempty : forall j, In j alive -> ~ (lo <= j <= hi)).
  { intros j Hj Hjb.
    destruct (bird_closest__singing_result alive lo hi x ltac:(exists j; auto))
      as [i [Hi [Hib Hclosest]]].
    assert (HiRange : 1 <= i <= n) by lia.
    destruct (bird_neighbors__singing_result n alive i Hn Hbounded HiRange)
      as [l [r [Hl [Hr [Hlin [Hrin [Hir Hbetween]]]]]]].
    assert (Hlx : l < x).
    { destruct Hlin as [->|Hlin]; [lia|].
      destruct (Z_lt_dec l x); [assumption|].
      pose proof (Hclosest l Hlin ltac:(lia)) as Hd.
      rewrite Z.abs_eq in Hd by lia.
      rewrite Z.abs_eq in Hd by lia. lia. }
    assert (Hxr : x < r).
    { destruct Hrin as [->|Hrin]; [lia|].
      destruct (Z_lt_dec x r); [assumption|].
      pose proof (Hclosest r Hrin ltac:(lia)) as Hd.
      rewrite Z.abs_neq in Hd by lia.
      rewrite Z.abs_neq in Hd by lia. lia. }
    apply (Hterminal i). split; [exact Hi|].
    assert (Hremember : Znth (i-1) b 0 = x).
    { rewrite <- (Hmatch i Hi), Hsong by assumption.
      rewrite (proj2 (Z.leb_le lo i) ltac:(lia)),
        (proj2 (Z.leb_le i hi) ltac:(lia)). reflexivity. }
    exists l, r. repeat split; try assumption; try lia; rewrite Hremember; lia. }
  intros j Hj.
  pose proof ((proj1 (Forall_forall _ _)) Hbounded j Hj) as Hjrange.
  specialize (Hsong j Hjrange).
  destruct (andb (lo <=? j) (j <=? hi)) eqn:Hinside.
  - apply andb_true_iff in Hinside as [Hlo Hhi].
    apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
    exfalso. apply (Hempty j Hj). lia.
  - specialize (Hmatch j Hj). rewrite Hsong in Hmatch. exact Hmatch.
Qed.
Lemma bird_list_realize_nat__singing_result : forall k (f : Z -> Z),
  exists c, List.length c = k /\
    forall j, (j < k)%nat -> List.nth j c 0 = f (Z.of_nat j).
Proof.
  induction k as [|k IH]; intros f.
  - exists (@nil Z). split; [reflexivity|]. intros j Hj. lia.
  - destruct (IH (fun j => f (j+1))) as [c [Hlen Hnth]].
    exists (f 0 :: c). split; [cbn; congruence|].
    intros [|j] Hj; [reflexivity|].
    change (List.nth j c 0 = f (Z.of_nat (S j))).
    rewrite Hnth by lia. rewrite Nat2Z.inj_succ. f_equal; lia.
Qed.
Lemma bird_list_realize__singing_result : forall n (f : Z -> Z),
  0 <= n -> exists c, Zlength c = n /\
    forall j, 1 <= j <= n -> Znth (j-1) c 0 = f j.
Proof.
  intros n f Hn.
  destruct (bird_list_realize_nat__singing_result (Z.to_nat n) (fun j => f (j+1)))
    as [c [Hlen Hnth]].
  exists c. split.
  - rewrite Zlength_correct, Hlen, Z2Nat.id by assumption. reflexivity.
  - intros j Hj. unfold Znth. rewrite Hnth by (zify; lia).
    rewrite Z2Nat.id by lia. f_equal; lia.
Qed.
Lemma bird_erase_restore__singing_result : forall n b u v a,
  0 <= n -> Forall (fun j => 1 <= j <= n) u ->
  BirdErase n b u v -> Zlength a = n ->
  (forall j, In j v -> Znth (j-1) a 0 = Znth (j-1) b 0) ->
  exists c, Zlength c = n /\ BirdSinging n a c /\
    forall j, In j u -> Znth (j-1) c 0 = Znth (j-1) b 0.
Proof.
  intros n b u v a Hn Hu [i [[Hi [l [r [Hl [Hr [Hir [Hbetween Hbi]]]]]]] ->]] Ha Hmatch.
  assert (Hib : 1 <= i <= n) by (apply ((proj1 (Forall_forall _ _)) Hu); assumption).
  assert (Hlb : 0 <= l).
  { destruct Hl as [->|Hl]; [lia|]. pose proof ((proj1 (Forall_forall _ _)) Hu l Hl) as Hlrange. cbn in Hlrange. lia. }
  assert (Hrb : r <= n+1).
  { destruct Hr as [->|Hr]; [lia|]. pose proof ((proj1 (Forall_forall _ _)) Hu r Hr) as Hrrange. cbn in Hrrange. lia. }
  set (x := Znth (i-1) b 0).
  set (lo := Z.min i x). set (hi := Z.max i x).
  assert (Hbounds : 1 <= lo <= x /\ x <= hi <= n /\ lo <= i <= hi).
  { unfold lo, hi, x. pose proof (Z.le_min_l i (Znth (i-1) b 0)).
    pose proof (Z.le_min_r i (Znth (i-1) b 0)).
    pose proof (Z.le_max_l i (Znth (i-1) b 0)).
    pose proof (Z.le_max_r i (Znth (i-1) b 0)).
    split; [split; [apply Z.min_glb; lia|lia]|].
    split; [split; [lia|apply Z.max_lub; lia]|lia]. }
  destruct (bird_list_realize__singing_result n
    (fun j => if andb (lo <=? j) (j <=? hi) then x else Znth (j-1) a 0) Hn)
    as [c [Hc Hcnth]].
  exists c. split; [exact Hc|]. split.
  - exists lo, x, hi. intuition.
  - intros j Hj. pose proof ((proj1 (Forall_forall _ _)) Hu j Hj) as Hjb.
    rewrite Hcnth by assumption.
    destruct (Z.eq_dec j i) as [->|Hji].
    + rewrite (proj2 (Z.leb_le lo i) ltac:(lia)),
        (proj2 (Z.leb_le i hi) ltac:(lia)). reflexivity.
    + assert (Hnot : andb (lo <=? j) (j <=? hi) = false).
      { destruct (andb (lo <=? j) (j <=? hi)) eqn:Heq; [|reflexivity].
        apply andb_true_iff in Heq as [Hlo Hhi].
        apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
        assert (Hinside : l < j < r).
        { unfold lo in Hlo. unfold hi in Hhi.
          destruct (Z_le_dec i x).
          - rewrite Z.min_l in Hlo by assumption. rewrite Z.max_r in Hhi by assumption.
            unfold x in *. lia.
          - rewrite Z.min_r in Hlo by lia. rewrite Z.max_l in Hhi by lia.
            unfold x in *. lia. }
        exfalso. apply Hji. now apply Hbetween. }
      rewrite Hnot. apply Hmatch. apply in_in_remove; assumption.
Qed.
Lemma bird_erase_reverse_singing__singing_result : forall n b u v,
  clos_refl_trans _ (BirdErase n b) u v ->
  0 <= n -> Forall (fun j => 1 <= j <= n) u ->
  forall a, Zlength a = n ->
  (forall j, In j v -> Znth (j-1) a 0 = Znth (j-1) b 0) ->
  exists c, Zlength c = n /\
    clos_refl_trans _ (BirdSinging n) a c /\
    forall j, In j u -> Znth (j-1) c 0 = Znth (j-1) b 0.
Proof.
  intros n b u v H. induction H; intros Hn Hu a Ha Hmatch.
  - destruct (bird_erase_restore__singing_result n b x y a Hn Hu H Ha Hmatch)
      as [c [Hc [Hsong Hcmatch]]].
    exists c. auto using rt_step.
  - exists a. auto using rt_refl.
  - assert (Hy : Forall (fun j => 1 <= j <= n) y).
    { apply Forall_forall. intros j Hj. apply ((proj1 (Forall_forall _ _)) Hu).
      apply (bird_erase_closure_subset__singing_result n b x y H). exact Hj. }
    destruct (IHclos_refl_trans2 Hn Hy a Ha Hmatch) as [d [Hd [Had Hdm]]].
    destruct (IHclos_refl_trans1 Hn Hu d Hd Hdm) as [c [Hc [Hdc Hcm]]].
    exists c. split; [exact Hc|]. split; [eapply rt_trans; eassumption|exact Hcm].
Qed.
Lemma bird_singing_wall_equivalence__singing_result : forall n a b,
  0 <= n -> Zlength a = n -> Zlength b = n ->
  (clos_refl_trans _ (BirdSinging n) a b <->
   exists alive,
    clos_refl_trans _ (BirdErase n b) (Zrange 1 (n+1)) alive /\
    (forall j, ~ BirdErasable n b alive j) /\
    (forall j, In j alive -> Znth (j-1) b 0 = Znth (j-1) a 0)).
Proof.
  intros n a b Hn Ha Hb.
  assert (Hrange : Forall (fun j => 1 <= j <= n) (Zrange 1 (n+1))).
  { apply Forall_forall. intros j Hj. apply In_Zrange in Hj. lia. }
  split.
  - intros Hsong.
    destruct (bird_terminal_exists__singing_result n b (Zrange 1 (n+1)))
      as [alive [Herase Hterminal]].
    assert (Hbounded : Forall (fun j => 1 <= j <= n) alive).
    { apply Forall_forall. intros j Hj. apply ((proj1 (Forall_forall _ _)) Hrange).
      apply (bird_erase_closure_subset__singing_result n b _ _ Herase). exact Hj. }
    exists alive. split; [exact Herase|]. split; [exact Hterminal|].
    assert (Hback : forall u v, clos_refl_trans _ (BirdSinging n) u v ->
      (forall j, In j alive -> Znth (j-1) v 0 = Znth (j-1) b 0) ->
      forall j, In j alive -> Znth (j-1) u 0 = Znth (j-1) b 0).
    { intros u v H. induction H; intros Hm.
      - eapply bird_terminal_singing_backward__singing_result; eassumption.
      - exact Hm.
      - apply IHclos_refl_trans1, IHclos_refl_trans2, Hm. }
    intros j Hj. symmetry. eapply Hback; [exact Hsong|intros; reflexivity|exact Hj].
  - intros [alive [Herase [Hterminal Hmatch]]].
    destruct (bird_erase_reverse_singing__singing_result n b _ _ Herase Hn Hrange a Ha
      ltac:(intros j Hj; symmetry; apply Hmatch; exact Hj))
      as [c [Hc [Hsong Hcm]]].
    assert (Hcb : c = b).
    { apply (proj2 (list_eq_ext c b 0)). split; [lia|].
      intros k Hk. replace k with ((k+1)-1) by lia.
      apply Hcm. apply In_Zrange. lia. }
    now subst c.
Qed.
Lemma prime_product_not_divisible__singing_result :
  forall p l,
    prime p ->
    Forall (fun x => 1 <= x < p) l ->
    ~ (p | fold_right Z.mul 1 l).
Proof.
  intros p l Hp Hall.
  induction Hall as [|x l Hx Hall IH]; simpl.
  - intros [q Hq].
    pose proof (prime_ge_2 p Hp).
    destruct (Z_le_gt_dec q 0); nia.
  - intros Hdiv.
    apply prime_mult in Hdiv; [|exact Hp].
    destruct Hdiv as [Hxdiv|Hrest].
    + destruct Hxdiv as [q Hq].
      pose proof (prime_ge_2 p Hp).
      destruct (Z_le_gt_dec q 0); nia.
    + exact (IH Hrest).
Qed.
Lemma NoDup_map_Zof_nat_seq__singing_result :
  forall start len,
    NoDup (map Z.of_nat (seq start len)).
Proof.
  intros.
  apply NoDup_map_NoDup_ForallPairs.
  - unfold ForallPairs. intros a b _ _ Heq.
    now apply Nat2Z.inj in Heq.
  - apply seq_NoDup.
Qed.
Lemma in_lucas_residues__singing_result :
  forall p x,
    1 < p ->
    In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) <->
    1 <= x < p.
Proof.
  intros p x Hp.
  rewrite in_map_iff.
  split.
  - intros [n [Hx Hin]].
    subst x.
    apply in_seq in Hin.
    zify; lia.
  - intros Hx.
    exists (Z.to_nat x).
    split.
    + rewrite Z2Nat.id by lia. reflexivity.
    + apply in_seq. zify; lia.
Qed.
Lemma prime_mul_mod_cancel__singing_result :
  forall p a x y,
    prime p -> 0 < a < p -> 1 <= x < p -> 1 <= y < p ->
    (a * x) mod p = (a * y) mod p -> x = y.
Proof.
  intros p a x y Hp Ha Hx Hy Heq.
  pose proof (prime_ge_2 p Hp) as Hp2.
  assert (Hdiv : (p | a * (x - y))).
  { apply Zmod_divide; [lia|].
    replace (a * (x - y)) with (a * x - a * y) by ring.
    rewrite Zminus_mod, Heq, Z.sub_diag.
    apply Z.mod_0_l; lia. }
  assert (Hrel : rel_prime p a).
  { apply rel_prime_sym.
    destruct Hp as [Hpgt Hall].
    apply Hall; lia. }
  pose proof (Gauss p a (x - y) Hdiv Hrel) as Hdivxy.
  destruct Hdivxy as [k Hk].
  assert (-p < x - y < p) by lia.
  subst.
  assert (-1 < k) by (apply (Zmult_lt_reg_r (-1) k p); lia).
  assert (k < 1) by (apply (Zmult_lt_reg_r k 1 p); lia).
  lia.
Qed.
Lemma prime_mul_residue_in_lucas_residues__singing_result :
  forall p a x,
    prime p -> 0 < a < p ->
    In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) ->
    In ((a * x) mod p)
      (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
  intros p a x Hp Ha Hx.
  pose proof (prime_ge_2 p Hp) as Hp2.
  apply in_lucas_residues__singing_result; [lia|].
  apply in_lucas_residues__singing_result in Hx; [|lia].
  split.
  - assert (Hrel_pa : rel_prime p a).
    { apply rel_prime_sym.
      destruct Hp as [Hpgt Hall]. apply Hall; lia. }
    assert (Hrel_px : rel_prime p x).
    { apply rel_prime_sym.
      destruct Hp as [Hpgt Hall]. apply Hall; lia. }
    pose proof (rel_prime_mult p a x Hrel_pa Hrel_px) as Hrel_p_ax.
    pose proof (Zrel_prime_neq_mod_0 (a * x) p ltac:(lia)
      (rel_prime_sym _ _ Hrel_p_ax)) as Hnz.
    pose proof (Z.mod_pos_bound (a * x) p ltac:(lia)) as Hbound.
    lia.
  - apply Z.mod_pos_bound; lia.
Qed.
Lemma prime_mul_residue_preimage__singing_result :
  forall p a z,
    prime p -> 0 < a < p ->
    In z (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))) ->
    exists x,
      (a * x) mod p = z /\
      In x (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
  intros p a z Hp Ha Hz.
  pose proof (prime_ge_2 p Hp) as Hp2.
  assert (Hrel_ap : rel_prime a p).
  { destruct Hp as [Hpgt Hall]. apply Hall; lia. }
  pose proof (rel_prime_bezout a p Hrel_ap) as Hbez.
  destruct Hbez as [u v Huv].
  exists ((u * z) mod p).
  assert (Hzrange : 1 <= z < p).
  { apply in_lucas_residues__singing_result in Hz; lia. }
  assert (Hmap : (a * ((u * z) mod p)) mod p = z).
  { rewrite (Z.mul_mod_idemp_r a (u * z) p) by lia.
    replace (a * (u * z)) with ((u * a) * z) by ring.
    assert (((u * a) * z) mod p = z mod p).
    { replace (u * a) with (1 - v * p) by lia.
      replace ((1 - v * p) * z) with (z + (-v * z) * p) by ring.
      rewrite Z.mod_add by lia. reflexivity. }
    rewrite H.
    apply Z.mod_small; lia. }
  split; [exact Hmap|].
  apply in_lucas_residues__singing_result; [lia|].
  pose proof (Z.mod_pos_bound (u * z) p ltac:(lia)) as Hbound.
  split; [|lia].
  destruct (Z.eq_dec ((u * z) mod p) 0) as [Hzero|Hnz]; [|lia].
  rewrite Hzero in Hmap.
  rewrite Z.mul_0_r in Hmap.
  rewrite Z.mod_0_l in Hmap by lia.
  lia.
Qed.
Lemma lucas_residues_mul_permutation__singing_result :
  forall p a,
    prime p -> 0 < a < p ->
    Permutation
      (map (fun x => (a * x) mod p)
        (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))))
      (map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
Proof.
  intros p a Hp Ha.
  pose proof (prime_ge_2 p Hp) as Hp2.
  apply NoDup_Permutation.
  - apply NoDup_map_NoDup_ForallPairs.
    + unfold ForallPairs. intros x y Hx Hy Heq.
      eapply prime_mul_mod_cancel__singing_result.
      * exact Hp.
      * exact Ha.
      * apply in_lucas_residues__singing_result in Hx; lia.
      * apply in_lucas_residues__singing_result in Hy; lia.
      * exact Heq.
    + apply NoDup_map_Zof_nat_seq__singing_result.
  - apply NoDup_map_Zof_nat_seq__singing_result.
  - intros z.
    rewrite in_map_iff.
    split.
    + intros [x [Hz Hx]].
      subst z.
      now apply prime_mul_residue_in_lucas_residues__singing_result.
    + intros Hz.
      destruct
        (prime_mul_residue_preimage__singing_result p a z Hp Ha Hz)
        as [x [Hmap Hx]].
      exists x. auto.
Qed.
Lemma fold_right_Zmul_permutation__singing_result :
  forall l1 l2,
    Permutation l1 l2 ->
    fold_right Z.mul 1 l1 = fold_right Z.mul 1 l2.
Proof.
  intros l1 l2 Hperm.
  induction Hperm; simpl.
  - reflexivity.
  - now rewrite IHHperm.
  - ring.
  - congruence.
Qed.
Lemma fold_right_Zmul_map_mod__singing_result :
  forall p a l,
    p <> 0 ->
    fold_right Z.mul 1 (map (fun x => (a * x) mod p) l) mod p =
    (a ^ Z.of_nat (length l) * fold_right Z.mul 1 l) mod p.
Proof.
  intros p a l Hp.
  induction l as [|x xs IH].
  - change (1 mod p = (a ^ 0 * 1) mod p).
    rewrite Z.pow_0_r. ring_simplify. reflexivity.
  - simpl.
    change (Z.pow_pos a (Pos.of_succ_nat (length xs))) with
      (a ^ Z.of_nat (S (length xs))).
    rewrite Nat2Z.inj_succ.
    rewrite Z.pow_succ_r by lia.
    rewrite <-
      (Z.mul_mod_idemp_r ((a * x) mod p)
        (fold_right Z.mul 1 (map (fun x0 => (a * x0) mod p) xs)) p)
      by exact Hp.
    rewrite IH.
    rewrite <-
      (Z.mul_mod (a * x) (a ^ Z.of_nat (length xs) *
        fold_right Z.mul 1 xs) p) by exact Hp.
    replace
      ((a * x) * (a ^ Z.of_nat (length xs) * fold_right Z.mul 1 xs))
      with
      ((a * a ^ Z.of_nat (length xs)) *
        (x * fold_right Z.mul 1 xs)) by ring.
    reflexivity.
Qed.
Lemma mod_eq_divide_sub__singing_result :
  forall p x y,
    p <> 0 -> x mod p = y mod p -> (p | x - y).
Proof.
  intros p x y Hp Hxy.
  apply Zmod_divide; [exact Hp|].
  rewrite Zminus_mod, Hxy, Z.sub_diag.
  apply Z.mod_0_l; exact Hp.
Qed.
Lemma divide_sub_mod_eq_one__singing_result :
  forall p x,
    p <> 0 -> (p | x - 1) -> x mod p = 1 mod p.
Proof.
  intros p x Hp Hdiv.
  destruct Hdiv as [k Hk].
  replace x with (1 + k * p) by lia.
  rewrite Z.mod_add by exact Hp.
  reflexivity.
Qed.
Lemma lucas_residues_length__singing_result :
  forall p,
    1 < p ->
    Z.of_nat (length (map Z.of_nat (seq 1 (Z.to_nat (p - 1))))) =
    p - 1.
Proof.
  intros p Hp.
  rewrite length_map, length_seq.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.
Lemma fermat_little_prime__singing_result :
  forall p a,
    prime p -> 0 < a < p ->
    a ^ (p - 1) mod p = 1 mod p.
Proof.
  intros p a Hp Ha.
  pose proof (prime_ge_2 p Hp) as Hp2.
  set (residues := map Z.of_nat (seq 1 (Z.to_nat (p - 1)))).
  set (P := fold_right Z.mul 1 residues).
  pose proof
    (lucas_residues_mul_permutation__singing_result p a Hp Ha)
    as Hperm.
  fold residues in Hperm.
  pose proof (fold_right_Zmul_permutation__singing_result _ _ Hperm)
    as Hprod_eq.
  pose proof (fold_right_Zmul_map_mod__singing_result p a residues
    ltac:(lia)) as Hmap_mod.
  rewrite Hprod_eq in Hmap_mod.
  assert (Hlength : Z.of_nat (length residues) = p - 1).
  { subst residues.
    apply lucas_residues_length__singing_result; lia. }
  rewrite Hlength in Hmap_mod.
  fold P in Hmap_mod.
  assert (Hmod : (a ^ (p - 1) * P) mod p = P mod p).
  { symmetry. exact Hmap_mod. }
  assert (Hdiv : (p | (a ^ (p - 1) - 1) * P)).
  { replace ((a ^ (p - 1) - 1) * P)
      with (a ^ (p - 1) * P - P) by ring.
    apply mod_eq_divide_sub__singing_result; [lia|exact Hmod]. }
  assert (Hrel : rel_prime p P).
  { apply prime_rel_prime; [exact Hp|].
    subst P residues.
    apply prime_product_not_divisible__singing_result; [exact Hp|].
    apply Forall_forall.
    intros x Hx.
    apply in_lucas_residues__singing_result in Hx; lia. }
  assert (Hdiv' : (p | a ^ (p - 1) - 1)).
  { replace ((a ^ (p - 1) - 1) * P)
      with (P * (a ^ (p - 1) - 1)) in Hdiv by ring.
    exact (Gauss p P (a ^ (p - 1) - 1) Hdiv Hrel). }
  apply divide_sub_mod_eq_one__singing_result; [lia|exact Hdiv'].
Qed.
Lemma bird_mod_trial__singing_result : forall k,
  2 <= k <= 31622 -> 1000000007 mod k <> 0.
Proof.
  assert (Hcert : forallb
    (fun k => negb (Z.eqb (1000000007 mod (Z.of_nat k+2)) 0))
    (seq 0 31621) = true) by (vm_compute; reflexivity).
  intros k Hk.
  rewrite forallb_forall in Hcert.
  assert (Hindex : In (Z.to_nat (k-2)) (seq 0 31621)).
  { apply in_seq. split; [lia|].
    change (Z.to_nat (k-2) < Z.to_nat 31621)%nat.
    apply (proj1 (Z2Nat.inj_lt (k-2) 31621 ltac:(lia) ltac:(lia))). lia. }
  specialize (Hcert (Z.to_nat (k-2)) Hindex). cbn beta in Hcert.
  rewrite Z2Nat.id in Hcert by lia.
  replace (k-2+2) with k in Hcert by lia.
  apply negb_true_iff in Hcert. now apply Z.eqb_neq in Hcert.
Qed.
Lemma bird_mod_prime__singing_result : prime 1000000007.
Proof.
  destruct (classic (prime 1000000007)) as [Hp|Hnp]; [exact Hp|].
  exfalso.
  destruct (not_prime_divide 1000000007 ltac:(lia) Hnp) as [d [Hd [q Hq]]].
  assert (Hqbound : 2 <= q) by nia.
  destruct (Z_le_dec d 31622) as [Hsmall|Hlarge].
  - apply (bird_mod_trial__singing_result d ltac:(lia)).
    apply (proj2 (Z.mod_divide 1000000007 d ltac:(lia))). exists q. exact Hq.
  - assert (Hsmall : q <= 31622) by nia.
    apply (bird_mod_trial__singing_result q ltac:(lia)).
    apply (proj2 (Z.mod_divide 1000000007 q ltac:(lia))). exists d. nia.
Qed.
Lemma bird_inverse_step__singing_result : forall p e,
  0 <= e -> p^(Z.succ e) mod 1000000007 = 1 ->
  (p * (p^e mod 1000000007)) mod 1000000007 = 1.
Proof.
  intros p e He Hfermat.
  rewrite (Z.mul_mod_idemp_r p (p^e) 1000000007) by discriminate.
  rewrite <- (Z.pow_succ_r p e He). exact Hfermat.
Qed.
Lemma bird_inverse__singing_result : forall p,
  1 <= p <= 1000000006 ->
  (p * (p ^ 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
  intros p Hp.
  assert (Hbig : 0 <= 1000000005) by lia.
  pose proof (fermat_little_prime__singing_result 1000000007 p
    bird_mod_prime__singing_result ltac:(lia)) as Hfermat.
  exact (bird_inverse_step__singing_result p 1000000005 Hbig Hfermat).
Qed.
Lemma bird_mod_pow__singing_result : forall a e m,
  m <> 0 -> 0 <= e -> (a mod m)^e mod m = a^e mod m.
Proof.
  intros a e m Hm He. exact (pow_mod_base__loop_transitions a m e Hm He).
Qed.
Lemma bird_inverse_powers__singing_result : forall p q k,
  (p*q) mod 1000000007 = 1 -> 0 <= k ->
  (p^k * q^k) mod 1000000007 = 1.
Proof.
  intros p q k Hpq Hk.
  rewrite <- Z.pow_mul_l.
  rewrite <- (bird_mod_pow__singing_result (p*q) k 1000000007 ltac:(discriminate) Hk).
  rewrite Hpq, Z.pow_1_l by assumption. reflexivity.
Qed.
Lemma bird_normalization_atoms__singing_result : forall p q s t,
  0 <= s -> 0 <= t -> (p*q) mod 1000000007 = 1 ->
  ((if 0 <=? s-t then p^(s-t) else q^(t-s)) * (p^t mod 1000000007))
    mod 1000000007 = p^s mod 1000000007.
Proof.
  intros p q s t Hs Ht Hinv.
  rewrite Z.mul_mod_idemp_r by discriminate.
  destruct (0 <=? s-t) eqn:Hd.
  - apply Z.leb_le in Hd.
    rewrite <- Z.pow_add_r by lia. f_equal. f_equal; lia.
  - apply Z.leb_gt in Hd.
    replace t with (s+(t-s)) at 2 by lia.
    rewrite Z.pow_add_r by lia.
    replace (q^(t-s) * (p^s * p^(t-s)))
      with (p^s * (p^(t-s) * q^(t-s))) by ring.
    rewrite <- (Z.mul_mod_idemp_r (p^s) (p^(t-s)*q^(t-s)) 1000000007)
      by discriminate.
    rewrite (bird_inverse_powers__singing_result p q (t-s) Hinv ltac:(lia)).
    now rewrite Z.mul_1_r.
Qed.
Lemma bird_normalization_cancel__singing_result : forall p b,
  1 <= p <= 1000000006 ->
  Forall (fun x => 0 <= x) b ->
  (BirdNormalizedWeight p b * (p^(Zlength b*(Zlength b+1)/2) mod 1000000007))
    mod 1000000007 = p^(ListLib.sum b) mod 1000000007.
Proof.
  intros p b Hp Hb.
  assert (Hs : 0 <= ListLib.sum b).
  { induction Hb; unfold ListLib.sum in *; cbn in *; lia. }
  assert (Ht : 0 <= Zlength b*(Zlength b+1)/2).
  { apply Z.div_pos; [pose proof (Zlength_nonneg b); nia|lia]. }
  unfold BirdNormalizedWeight, BirdPower.
  pose proof (bird_inverse__singing_result p Hp) as Hinv.
  remember (p^1000000005 mod 1000000007) as q eqn:Hq. clear Hq.
  rewrite Z.mul_mod_idemp_l by discriminate.
  replace (-(ListLib.sum b - Zlength b * (Zlength b+1)/2))
    with (Zlength b*(Zlength b+1)/2 - ListLib.sum b) by lia.
  exact (bird_normalization_atoms__singing_result p q (ListLib.sum b)
    (Zlength b*(Zlength b+1)/2) Hs Ht Hinv).
Qed.
Lemma bird_fold_permutation__singing_result : forall (A : Type) (f : A -> Z) u v,
  Permutation u v ->
  fold_right (fun x z => f x+z) 0 u = fold_right (fun x z => f x+z) 0 v.
Proof.
  intros A f u v H. induction H; cbn; try congruence. ring.
Qed.
Lemma bird_sum_domains_mod__singing_result : forall (A : Type) (P Q : A -> Prop)
  (FP : Finite P) (FQ : Finite Q) (f g : A -> Z) m,
  m <> 0 -> (forall x, P x <-> Q x) ->
  (forall x, P x -> f x mod m = g x mod m) ->
  @Sum.sum A P FP f mod m = @Sum.sum A Q FQ g mod m.
Proof.
  intros A P Q FP FQ f g m Hm Hdom Hfg.
  assert (Hperm : Permutation (@enum A P FP) (@enum A Q FQ)).
  { apply NoDup_Permutation; [apply enum_nodup|apply enum_nodup|].
    intros x. rewrite <- !enum_ok. apply Hdom. }
  assert (Hfold : forall l, (forall x, In x l -> P x) ->
    fold_right (fun x z => f x+z) 0 l mod m =
    fold_right (fun x z => g x+z) 0 l mod m).
  { induction l as [|x xs IH]; intros Hl; cbn; [reflexivity|].
    rewrite (Z.add_mod (f x) (fold_right (fun y z => f y+z) 0 xs) m Hm).
    rewrite (Z.add_mod (g x) (fold_right (fun y z => g y+z) 0 xs) m Hm).
    rewrite Hfg by (apply Hl; now left).
    rewrite IH; [reflexivity|]. intros y Hy. apply Hl. now right. }
  unfold Sum.sum. rewrite Hfold.
  - rewrite (bird_fold_permutation__singing_result A g _ _ Hperm). reflexivity.
  - intros x Hx. now apply enum_ok.
Qed.
Lemma bird_echo_finite_normalized_sum__singing_result : forall a n p,
  1 <= n -> 1 <= p <= 1000000006 -> Zlength a = n+2 ->
  (forall j, 1 <= j <= n -> 0 <= Znth j a 0 <= n) ->
  BirdEchoSum (sublist 1 (n+1) a) n p mod 1000000007 =
  (BirdWallWeight a n p (n+1) * (p^(n*(n+1)/2) mod 1000000007)) mod 1000000007.
Proof.
  intros a n p Hn Hp Ha Hab.
  assert (Ha0 : Zlength (sublist 1 (n+1) a) = n).
  { rewrite Zlength_sublist by lia. lia. }
  assert (Hnz : (n+1 =? 0) = false) by (apply Z.eqb_neq; lia).
  unfold BirdEchoSum, BirdWallWeight. rewrite Hnz.
  rewrite Z.min_r by lia.
  rewrite Z.mul_mod_idemp_l by discriminate.
  rewrite <- Sum.sum_factor_r.
  eapply bird_sum_domains_mod__singing_result; [discriminate| |].
  - intros b. split.
    + intros [[Hb Hbb] Hsing]. split; [auto|].
      apply (proj1 (bird_singing_wall_equivalence__singing_result n _ b ltac:(lia) Ha0 Hb))
        in Hsing.
      destruct Hsing as [alive [Herase [Hterminal Hmatch]]].
      unfold BirdWallPrefix. rewrite Z.min_r by lia.
      exists alive. split; [exact Herase|]. split; [exact Hterminal|]. split; [|lia].
      intros j Hj. rewrite Hmatch by exact Hj.
      pose proof (bird_erase_closure_subset__singing_result n b _ _ Herase j Hj) as Hjr.
      apply In_Zrange in Hjr.
      rewrite Znth_sublist by lia. f_equal; lia.
    + intros [[Hb Hbb] Hwall]. split; [auto|].
      apply (proj2 (bird_singing_wall_equivalence__singing_result n _ b ltac:(lia) Ha0 Hb)).
      unfold BirdWallPrefix in Hwall. rewrite Z.min_r in Hwall by lia.
      destruct Hwall as [alive [Herase [Hterminal [Hmatch _]]]].
      exists alive. split; [exact Herase|]. split; [exact Hterminal|].
      intros j Hj. rewrite Hmatch by exact Hj.
      pose proof (bird_erase_closure_subset__singing_result n b _ _ Herase j Hj) as Hjr.
      apply In_Zrange in Hjr.
      rewrite Znth_sublist by lia. f_equal; lia.
  - intros b [[Hb Hbb] Hsing].
    rewrite <- Hb.
    symmetry. apply bird_normalization_cancel__singing_result; [exact Hp|].
    eapply Forall_impl; [|exact Hbb]. intros x Hx. cbn in Hx. lia.
Qed.
Lemma complete_init__initialization : forall p n fs gs,
  1 <= n -> Zlength fs = n+2 ->
  (forall k, 0 <= k <= n+1 -> Znth k fs 0 = 0 /\ Znth k gs 0 = 0) ->
  BirdCompleteTable p n 1 1 (replace_Znth 0 1 fs) gs.
Proof.
  intros p n fs gs Hn Hlen Hz.
  assert (Hbase : Znth 0 (replace_Znth 0 1 fs) 0 = 1).
  { apply Znth_replace_Znth_Same. lia. }
  assert (Hpos : forall k, 1 <= k <= n+1 ->
    Znth k (replace_Znth 0 1 fs) 0 = 0 /\ Znth k gs 0 = 0).
  { intros k Hk. rewrite Znth_replace_Znth_Diff by lia. apply Hz. lia. }
  unfold BirdCompleteTable.
  split; [exact Hbase |].
  split; [apply (proj2 (Hz 0 ltac:(lia))) |].
  split; [intros m Hm; lia |].
  split.
  - intros _. destruct (Hpos 1 ltac:(lia)) as [Hf Hg].
    rewrite Hf, Hg. unfold BirdPivotPartial, BirdWeightedPartial.
    rewrite !sum_Z_range_empty by lia. split; reflexivity.
  - split.
    + intros m Hm. apply Hpos. lia.
    + intros m Hm. destruct (Z.eq_dec m 0) as [-> | Hm0].
      * rewrite Hbase, (proj2 (Hz 0 ltac:(lia))). lia.
      * destruct (Hpos m ltac:(lia)) as [Hf Hg]. rewrite Hf, Hg. lia.
Qed.
Lemma wall_init__initialization : forall a n p ws,
  1 <= n -> Zlength ws = n+2 ->
  (forall k, 0 <= k <= n+1 -> Znth k ws 0 = 0) ->
  BirdWallTable a n p 1 0 (replace_Znth 0 1 ws).
Proof.
  intros a n p ws Hn Hlen Hz.
  assert (Hbase : Znth 0 (replace_Znth 0 1 ws) 0 = 1).
  { apply Znth_replace_Znth_Same. lia. }
  assert (Hpos : forall k, 1 <= k <= n+1 ->
    Znth k (replace_Znth 0 1 ws) 0 = 0).
  { intros k Hk. rewrite Znth_replace_Znth_Diff by lia. apply Hz. lia. }
  assert (Hempty : BirdWallPartial a n p 1 0 = 0).
  { unfold BirdWallPartial.
    transitivity (Sum.sum
      (fun j => 0 <= j < 0 /\ BirdWallCompatible a n j 1) (fun _ => 0) mod 1000000007).
    - f_equal; apply Sum.sum_ext; intros x [Hx _]; lia.
    - rewrite Sum.sum_zero. reflexivity. }
  unfold BirdWallTable. split; [exact Hbase |].
  split; [intros j Hj; lia |].
  split; [intros _; rewrite Hempty; apply Hpos; lia |].
  split.
  - intros j Hj. apply Hpos. lia.
  - intros j Hj. destruct (Z.eq_dec j 0) as [-> | Hj0].
    + rewrite Hbase. lia.
    + rewrite Hpos by lia. lia.
Qed.
Lemma bird_range_snoc__wall_updates : forall j,
  0 <= j -> Zrange 0 (j+1) = Zrange 0 j ++ [j].
Proof.
  intros j Hj. unfold Zrange.
  replace (Z.to_nat (j+1-0)) with (Z.to_nat (j-0)+1)%nat by lia.
  rewrite Zrange_aux_app.
  replace (0 + Z.of_nat (Z.to_nat (j-0))) with j by lia.
  reflexivity.
Qed.
Lemma bird_wall_partial_step__wall_updates : forall a n p i j,
  0 <= j < i -> i <= n+1 -> BirdWallCompatible a n j i ->
  BirdWallPartial a n p i (j+1) =
  (BirdWallPartial a n p i j +
    BirdWallWeight a n p j * BirdCompleteWeight p (i-j-1)) mod 1000000007.
Proof.
  intros a n p i j Hj Hi Hcompat.
  unfold BirdWallPartial, Sum.sum.
  cbn [enum finite_Z_range'].
  rewrite bird_range_snoc__wall_updates by lia.
  rewrite filter_app, fold_Zsum_app.
  cbn [filter fold_right].
  destruct (prop_dec (BirdWallCompatible a n j i)); [|contradiction].
  cbn [fold_right].
  try rewrite Z.add_0_r.
  symmetry. apply Z.add_mod_idemp_l. discriminate.
Qed.
Lemma bird_wall_table_update__wall_updates : forall a n p i j ws fs gs,
  1 <= i <= n+1 -> 0 <= j < i -> Zlength ws = n+2 ->
  BirdCompleteTable p n (n+1) 1 fs gs ->
  BirdWallTable a n p i j ws -> BirdWallCompatible a n j i ->
  BirdWallTable a n p i (j+1)
    (replace_Znth i ((Znth i ws 0 + Znth j ws 0 * Znth (i-j-1) fs 0)
      mod 1000000007) ws).
Proof.
  intros a n p i j ws fs gs Hi Hj Hlen Hcomplete Hwall Hcompat.
  destruct Hwall as [Hbase [Hprev [Hactive [Hlater Hbounds]]]].
  destruct Hcomplete as [Hfbase [Hgbase [Hcompleted Hrest]]].
  assert (Hjval : Znth j ws 0 = BirdWallWeight a n p j).
  { destruct (Z.eq_dec j 0) as [-> | Hneq].
    - rewrite Hbase. reflexivity.
    - apply Hprev. lia. }
  assert (Hgap : Znth (i-j-1) fs 0 = BirdCompleteWeight p (i-j-1)).
  { destruct (Z.eq_dec (i-j-1) 0) as [Hz | Hnz].
    - rewrite Hz, Hfbase. reflexivity.
    - apply (proj1 (Hcompleted (i-j-1) ltac:(lia))). }
  assert (Hnew : (Znth i ws 0 + Znth j ws 0 * Znth (i-j-1) fs 0)
      mod 1000000007 = BirdWallPartial a n p i (j+1)).
  { rewrite Hactive by lia. rewrite Hjval, Hgap.
    symmetry. apply bird_wall_partial_step__wall_updates; auto; lia. }
  unfold BirdWallTable.
  split.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hbase.
  - split.
    + intros k Hk. rewrite Znth_replace_Znth_Diff by lia. apply Hprev. exact Hk.
    + split.
      * intros _. rewrite Znth_replace_Znth_Same by lia. exact Hnew.
      * split.
        -- intros k Hk. rewrite Znth_replace_Znth_Diff by lia. apply Hlater. exact Hk.
        -- intros k Hk. destruct (Z.eq_dec i k) as [<- | Hneq].
           ++ rewrite Znth_replace_Znth_Same by lia. apply Z.mod_pos_bound. lia.
           ++ rewrite Znth_replace_Znth_Diff by lia. apply Hbounds. exact Hk.
Qed.
Lemma bird_wall_table_crem_update__wall_updates : forall a n p i j ws fs gs,
  1 <= i <= n+1 -> 0 <= j < i -> Zlength ws = n+2 ->
  BirdCompleteTable p n (n+1) 1 fs gs ->
  BirdWallTable a n p i j ws -> BirdWallCompatible a n j i ->
  BirdWallTable a n p i (j+1)
    (replace_Znth i (Z.rem (Znth i ws 0 + Znth j ws 0 * Znth (i-j-1) fs 0)
      1000000007) ws).
Proof.
  intros a n p i j ws fs gs Hi Hj Hlen Hcomplete Hwall Hcompat.
  pose proof Hwall as [Hb [Hp [Ha [Hz Hwbound]]]].
  pose proof Hcomplete as [Hfb [Hgb [Hc [Hca [Hcz Hfbound]]]]].
  pose proof (Hwbound i ltac:(lia)) as Hwi.
  pose proof (Hwbound j ltac:(lia)) as Hwj.
  pose proof (Hfbound (i-j-1) ltac:(lia)) as Hfgap.
  assert (Hnonneg : 0 <= Znth i ws 0 + Znth j ws 0 * Znth (i-j-1) fs 0) by nia.
  rewrite Z.rem_mod_nonneg by lia.
  eapply bird_wall_table_update__wall_updates; eauto.
Qed.
Lemma bird_sum_domain__wall_control : forall (P Q : Z -> Prop)
  (FP : Finite P) (FQ : Finite Q) (f : Z -> Z),
  (forall x, P x <-> Q x) -> @Sum.sum Z P FP f = @Sum.sum Z Q FQ f.
Proof.
  intros P Q FP FQ f Heq.
  assert (Hp : Permutation (@enum Z P FP) (@enum Z Q FQ)).
  { apply NoDup_Permutation.
    - apply enum_nodup.
    - apply enum_nodup.
    - intros x. rewrite <- (enum_ok x), <- (enum_ok x). apply Heq. }
  unfold Sum.sum. induction Hp; simpl; try lia.
Qed.
Lemma bird_wall_partial_skip__wall_control : forall a n p i j,
  0 <= j < i -> ~ BirdWallCompatible a n j i ->
  BirdWallPartial a n p i (j+1) = BirdWallPartial a n p i j.
Proof.
  intros a n p i j Hj Hno. unfold BirdWallPartial.
  f_equal. apply bird_sum_domain__wall_control.
  intros x. split.
  - intros [[Hx Hstop] Hcompat]. split; [|exact Hcompat].
    assert (x <> j) by (intro E; subst x; contradiction). lia.
  - intros [Hrange Hcompat]. split; [lia|exact Hcompat].
Qed.
Lemma bird_wall_table_skip__wall_control : forall a n p i j ws,
  0 <= j < i -> ~ BirdWallCompatible a n j i ->
  BirdWallTable a n p i j ws -> BirdWallTable a n p i (j+1) ws.
Proof.
  intros a n p i j ws Hj Hno [H0 [Hdone [Hactive [Hzero Hrange]]]].
  unfold BirdWallTable. split; [exact H0|]. split; [exact Hdone|].
  split.
  - intros Hi. rewrite bird_wall_partial_skip__wall_control by assumption. apply Hactive; exact Hi.
  - split; assumption.
Qed.
Lemma bird_weighted_bounds__weighted_safety (x y s t g : Z) :
  0 <= x < 1000000007 -> 0 <= y < 1000000007 ->
  0 <= s < 1000000007 -> 0 <= t < 1000000007 ->
  0 <= g < 1000000007 ->
  let c := Z.rem (x*y) 1000000007 in
  let d := Z.rem (s-t+1000000007) 1000000007 in
  0 <= c*d /\ c*d <= 1000000012000000036 /\
  0 <= g+c*d /\ g+c*d <= 1000000013000000042.
Proof.
  intros Hx Hy Hs Ht Hg c d.
  assert (Hxy : 0 <= x*y) by nia.
  assert (Hst : 0 <= s-t+1000000007) by lia.
  pose proof (Z.rem_bound_pos (x*y) 1000000007 Hxy ltac:(lia)) as Hc.
  pose proof (Z.rem_bound_pos (s-t+1000000007) 1000000007 Hst ltac:(lia)) as Hd.
  fold c in Hc. fold d in Hd.
  assert (Hprod : 0 <= c*d) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hupper : c*d <= 1000000012000000036).
  { assert (Hmul : c*d <= 1000000006*1000000006).
    { apply Z.mul_le_mono_nonneg; lia. }
    nia. }
  lia.
Qed.
