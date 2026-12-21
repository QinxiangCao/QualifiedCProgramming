Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import p3952_goal.

Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2017.P3952.p3952_lib.
Local Open Scope sac.


(* Fast path for generated conjunctions. Leaf solver is supplied by the proof.
   No normalization or unbounded search; use ordinary tactics for other shapes. *)
Ltac qcp_fast_parts leaf :=
  lazymatch goal with
  | |- _ |-- ?A && ?B => apply _derivable1_andp_intros; qcp_fast_parts leaf
  | |- _ |-- “ _ ” => apply dump_spatial_left; leaf
  | _ => cancel
  end.

(* Bound exploratory solvers locally; timeout leaves the obligation unproved. *)
Ltac qcp_try_arith := first [assumption | reflexivity | timeout 2 lia | timeout 3 nia].

Lemma p3952_existsb_firstn_succ (xs : list Z) (n : nat) (key : Z)
  (Hin : (n < length xs)%nat) :
  existsb (Z.eqb key) (firstn (S n) xs) =
  orb (existsb (Z.eqb key) (firstn n xs)) (Z.eqb key (nth n xs 0)).
Proof.
  revert xs Hin; induction n as [| n IH]; intros xs Hin.
  - destruct xs as [| x xs].
    + inversion Hin.
    + cbn; destruct (Z.eqb key x); reflexivity.
  - destruct xs as [| x xs].
    + inversion Hin.
    + simpl in Hin.
      change ((Z.eqb key x || existsb (Z.eqb key) (firstn (S n) xs)) =
        ((Z.eqb key x || existsb (Z.eqb key) (firstn n xs)) || Z.eqb key (nth n xs 0)))%bool.
      assert (Hin_tail : (n < length xs)%nat) by lia.
      rewrite (IH xs Hin_tail).
      rewrite orb_assoc; reflexivity.
Qed.

Lemma p3952_contains_succ (xs : list Z) (n key : Z) :
  0 <= n -> (Z.to_nat n < length xs)%nat ->
  p3952_contains xs n key = 0 -> nth (Z.to_nat n) xs 0 <> key ->
  p3952_contains xs (n + 1) key = 0.
Proof.
  intros Hn Hin Hprefix Hnth.
  unfold p3952_contains in *.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n))
    by (rewrite Z.add_comm, Z2Nat.inj_add by lia; cbn; lia).
  destruct (existsb (Z.eqb key) (firstn (Z.to_nat n) xs)) eqn:Hprefix_bool;
    [inversion Hprefix | idtac].
  rewrite (p3952_existsb_firstn_succ xs (Z.to_nat n) key Hin).
  rewrite Hprefix_bool; cbn.
  destruct (key =? nth (Z.to_nat n) xs 0) eqn:Hhead; cbn;
    [exfalso; apply Hnth; symmetry; apply Z.eqb_eq; auto | reflexivity].
Qed.

Lemma p3952_existsb_firstn_mono (xs : list Z) (f : Z -> bool) (a b : nat) :
  (a <= b)%nat ->
  existsb f (firstn a xs) = true -> existsb f (firstn b xs) = true.
Proof.
  revert xs a; induction b as [| b IH]; intros xs a Hle Ha.
  - assert (a = 0)%nat by lia; subst a; cbn in Ha; discriminate.
  - destruct a as [| a].
    + cbn in Ha; discriminate.
    + destruct xs as [| x xs]; cbn in Ha |- *.
      * discriminate.
      * apply orb_true_iff in Ha; apply orb_true_iff.
        destruct Ha as [Hx | Htail]; [left; exact Hx | right].
        apply (IH xs a); [lia | exact Htail].
Qed.

Lemma p3952_contains_hit_ge (xs : list Z) (n m key : Z) :
  0 <= n -> n + 1 <= m -> (Z.to_nat n < length xs)%nat ->
  nth (Z.to_nat n) xs 0 = key -> p3952_contains xs m key = 1.
Proof.
  intros Hn Hle Hin Hnth.
  assert (HleNat : (S (Z.to_nat n) <= Z.to_nat m)%nat).
  { assert (HtoNat : (Z.to_nat (n + 1) <= Z.to_nat m)%nat)
      by (apply Z2Nat.inj_le; lia).
    replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) in HtoNat
      by (rewrite Z.add_comm, Z2Nat.inj_add by lia; cbn; lia).
    exact HtoNat. }
  assert (Hhead : Z.eqb key (nth (Z.to_nat n) xs 0) = true)
    by (apply Z.eqb_eq; symmetry; exact Hnth).
  assert (Hsmall : existsb (Z.eqb key) (firstn (S (Z.to_nat n)) xs) = true).
  { rewrite (p3952_existsb_firstn_succ xs (Z.to_nat n) key Hin).
    rewrite Hhead; destruct (existsb (Z.eqb key) (firstn (Z.to_nat n) xs)); reflexivity. }
  assert (Hlarge : existsb (Z.eqb key) (firstn (Z.to_nat m) xs) = true)
    by exact (p3952_existsb_firstn_mono xs (Z.eqb key) (S (Z.to_nat n)) (Z.to_nat m) HleNat Hsmall).
  unfold p3952_contains; rewrite Hlarge; reflexivity.
Qed.

Lemma p3952_at_Znth (xs : list Z) (i : Z) :
  p3952_at xs i = Znth i xs 0.
Proof.
  unfold p3952_at, Znth; reflexivity.
Qed.

Lemma p3952_run_zero (vars lows highs : list Z)
  (state : option (list p3952_frame * Z)) :
  p3952_run vars lows highs 0 state = state.
Proof.
  destruct vars; destruct lows; destruct highs; reflexivity.
Qed.

Lemma p3952_run_succ_last_nat (vars lows highs : list Z) (n : nat)
  (state : option (list p3952_frame * Z))
  (Hv : (n < length vars)%nat) (Hl : (n < length lows)%nat)
  (Hh : (n < length highs)%nat) :
  p3952_run vars lows highs (S n) state =
  p3952_step (nth n vars 0) (nth n lows 0) (nth n highs 0)
    (p3952_run vars lows highs n state).
Proof.
  revert state. generalize dependent highs. generalize dependent lows.
  generalize dependent vars. induction n as [| n IH]; intros vars Hv lows Hl highs Hh state.
  - destruct vars as [| v vars]; simpl in Hv; [lia |].
    destruct lows as [| l lows]; simpl in Hl; [lia |].
    destruct highs as [| h highs]; simpl in Hh; [lia |].
    simpl; rewrite !p3952_run_zero; reflexivity.
  - destruct vars as [| v vars]; simpl in Hv; [lia |].
    destruct lows as [| l lows]; simpl in Hl; [lia |].
    destruct highs as [| h highs]; simpl in Hh; [lia |].
    simpl; apply IH; lia.
Qed.

Lemma p3952_run_succ (vars lows highs : list Z) (n : Z)
  (state : option (list p3952_frame * Z)) :
  0 <= n -> (Z.to_nat n < length vars)%nat ->
  (Z.to_nat n < length lows)%nat -> (Z.to_nat n < length highs)%nat ->
  p3952_run vars lows highs (Z.to_nat (n + 1)) state =
  p3952_step (p3952_at vars n) (p3952_at lows n) (p3952_at highs n)
    (p3952_run vars lows highs (Z.to_nat n) state).
Proof.
  intros Hn Hv Hl Hh.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n))
    by (rewrite Z.add_comm, Z2Nat.inj_add by lia; cbn; lia).
  unfold p3952_at; apply p3952_run_succ_last_nat; assumption.
Qed.

Lemma p3952_rev_cons (A : Type) (x : A) (xs : list A) :
  rev (x :: xs) = rev xs ++ (x :: nil).
Proof.
  simpl; reflexivity.
Qed.

Lemma p3952_stack_succ_nat (sv sr : list Z) (n : nat)
  (Hv : (n < length sv)%nat) (Hr : (n < length sr)%nat) :
  rev (combine (firstn (S n) sv) (firstn (S n) sr)) =
  (nth n sv 0, nth n sr 0) :: rev (combine (firstn n sv) (firstn n sr)).
Proof.
  generalize dependent sr. generalize dependent sv.
  induction n as [| n IH]; intros sv Hv sr Hr.
  - destruct sv as [| v sv]; simpl in Hv; [lia |].
    destruct sr as [| r sr]; simpl in Hr; [lia |].
    simpl; reflexivity.
  - destruct sv as [| v sv]; simpl in Hv; [lia |].
    destruct sr as [| r sr]; simpl in Hr; [lia |].
    change (rev ((v, r) :: combine (firstn (S n) sv) (firstn (S n) sr)) =
      (nth n sv 0, nth n sr 0) ::
        rev ((v, r) :: combine (firstn n sv) (firstn n sr))).
    rewrite !p3952_rev_cons.
    rewrite IH by lia; reflexivity.
Qed.

Lemma p3952_stack_succ (sv sr : list Z) (depth : Z) :
  0 <= depth -> (Z.to_nat depth < length sv)%nat ->
  (Z.to_nat depth < length sr)%nat ->
  p3952_stack sv sr (depth + 1) =
  (p3952_at sv depth, p3952_at sr depth) :: p3952_stack sv sr depth.
Proof.
  intros Hd Hv Hr. unfold p3952_stack, p3952_at.
  replace (Z.to_nat (depth + 1)) with (S (Z.to_nat depth))
    by (rewrite Z.add_comm, Z2Nat.inj_add by lia; cbn; lia).
  apply p3952_stack_succ_nat; assumption.
Qed.

Lemma p3952_stack_pop (sv sr : list Z) (depth : Z) :
  0 < depth -> (Z.to_nat (depth - 1) < length sv)%nat ->
  (Z.to_nat (depth - 1) < length sr)%nat ->
  p3952_stack sv sr depth =
  (p3952_at sv (depth - 1), p3952_at sr (depth - 1)) :: p3952_stack sv sr (depth - 1).
Proof.
  intros Hd Hv Hr.
  assert (Hsucc := p3952_stack_succ sv sr (depth - 1) ltac:(lia) Hv Hr).
  replace ((depth - 1) + 1) with depth in Hsucc by lia.
  exact Hsucc.
Qed.

Lemma p3952_input_indices (lines claimed done : Z) (vars lows highs : list Z) :
  p3952_input lines claimed vars lows highs -> 0 <= done -> done < lines ->
  (Z.to_nat done < length vars)%nat /\
  (Z.to_nat done < length lows)%nat /\
  (Z.to_nat done < length highs)%nat /\
  p3952_at vars done = Znth done vars 0 /\
  p3952_at lows done = Znth done lows 0 /\
  p3952_at highs done = Znth done highs 0.
Proof.
  intros Hinput Hdone_lo Hdone_hi.
  assert (Hinput_copy := Hinput); unfold p3952_input in Hinput.
  destruct Hinput as [Hlines [Hclaimed [Hlen_vars [Hlen_lows [Hlen_highs Hwellformed]]]]].
  split; [apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; lia |].
  split; [apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; lia |].
  split; [apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; lia |].
  split; [apply p3952_at_Znth |].
  split; [apply p3952_at_Znth | apply p3952_at_Znth].
Qed.

Lemma p3952_input_good_at (lines claimed done : Z) (vars lows highs : list Z) :
  p3952_input lines claimed vars lows highs -> 0 <= done -> done < lines ->
  p3952_at vars done <> -1 ->
  0 <= p3952_at vars done < 26 /\ p3952_at vars done <> 13 /\
  1 <= p3952_at lows done <= 100 /\ 1 <= p3952_at highs done <= 100.
Proof.
  intros Hinput Hdone_lo Hdone_hi Hnotclose.
  assert (Hinput_copy := Hinput); unfold p3952_input in Hinput_copy.
  destruct Hinput_copy as [Hlines [Hclaimed [Hlen_vars [Hlen_lows [Hlen_highs Hwellformed]]]]].
  specialize (Hwellformed done ltac:(lia)).
  destruct Hwellformed as [[Hclose | Hgood] Hbounds].
  - contradiction.
  - specialize (Hbounds Hnotclose).
    destruct Hgood as [[Hvar_lo Hvar_hi] Hvar_ne13].
    destruct Hbounds as [Hlow Hhigh].
    split; [split; assumption |].
    split; [exact Hvar_ne13 |].
    split; [exact Hlow | exact Hhigh].
Qed.

Lemma p3952_length_replace_nth (xs : list Z) (n : nat) (v : Z) :
  length (replace_nth n xs v) = length xs.
Proof.
  revert xs; induction n as [| n IH]; intros xs.
  - destruct xs as [| x xs]; reflexivity.
  - destruct xs as [| x xs]; [reflexivity | cbn; rewrite IH; reflexivity].
Qed.

Lemma p3952_firstn_replace_nth (xs : list Z) (n : nat) (v : Z) :
  firstn n (replace_nth n xs v) = firstn n xs.
Proof.
  revert xs; induction n as [| n IH]; intros xs.
  - destruct xs as [| x xs]; reflexivity.
  - destruct xs as [| x xs]; [reflexivity | cbn; rewrite IH; reflexivity].
Qed.

Lemma p3952_nth_replace_nth_same (xs : list Z) (n : nat) (v d : Z) :
  (n < length xs)%nat -> nth n (replace_nth n xs v) d = v.
Proof.
  revert xs; induction n as [| n IH]; intros xs Hlen.
  - destruct xs as [| x xs]; [cbn in Hlen; lia | cbn; reflexivity].
  - destruct xs as [| x xs]; [cbn in Hlen; lia |].
    cbn in Hlen; cbn; apply IH; lia.
Qed.

Lemma p3952_nth_replace_nth_diff (xs : list Z) (i j : nat) (v d : Z) :
  (i < length xs)%nat -> (j < length xs)%nat -> i <> j ->
  nth i (replace_nth j xs v) d = nth i xs d.
Proof.
  revert xs j; induction i as [| i IH]; intros xs j Hi Hj Hneq.
  - destruct xs as [| x xs]; [cbn in Hi; lia |].
    destruct j as [| j]; [exfalso; apply Hneq; reflexivity | cbn; reflexivity].
  - destruct xs as [| x xs]; [cbn in Hi; lia |].
    destruct j as [| j].
    + cbn; reflexivity.
    + cbn in Hi, Hj; cbn; apply (IH xs j); try lia.
Qed.

Lemma p3952_at_replace_same (xs : list Z) (i v : Z) :
  0 <= i -> (Z.to_nat i < length xs)%nat ->
  p3952_at (replace_Znth i v xs) i = v.
Proof.
  intros Hi Hin; unfold p3952_at, replace_Znth.
  apply p3952_nth_replace_nth_same; assumption.
Qed.

Lemma p3952_at_replace_diff (xs : list Z) (i j v : Z) :
  0 <= i -> 0 <= j -> i <> j ->
  (Z.to_nat i < length xs)%nat -> (Z.to_nat j < length xs)%nat ->
  p3952_at (replace_Znth j v xs) i = p3952_at xs i.
Proof.
  intros Hi Hj Hneq Hin_i Hin_j; unfold p3952_at, replace_Znth.
  apply p3952_nth_replace_nth_diff; try assumption.
  intro Hnat; apply Hneq; apply (f_equal Z.of_nat) in Hnat;
    rewrite Z2Nat.id, Z2Nat.id in Hnat by lia; exact Hnat.
Qed.

Lemma p3952_stack_replace_prefix (sv sr : list Z) (depth variable rank : Z) :
  0 <= depth ->
  p3952_stack (replace_Znth depth variable sv) (replace_Znth depth rank sr) depth =
  p3952_stack sv sr depth.
Proof.
  intros Hdepth; unfold p3952_stack, replace_Znth.
  rewrite !p3952_firstn_replace_nth; reflexivity.
Qed.

Lemma p3952_stack_push (sv sr : list Z) (depth variable rank : Z) :
  0 <= depth -> (Z.to_nat depth < length sv)%nat ->
  (Z.to_nat depth < length sr)%nat ->
  p3952_stack (replace_Znth depth variable sv) (replace_Znth depth rank sr) (depth + 1) =
  (variable, rank) :: p3952_stack sv sr depth.
Proof.
  intros Hdepth Hv Hr.
  assert (Hv' : (Z.to_nat depth < length (replace_Znth depth variable sv))%nat).
  { unfold replace_Znth; rewrite p3952_length_replace_nth; exact Hv. }
  assert (Hr' : (Z.to_nat depth < length (replace_Znth depth rank sr))%nat).
  { unfold replace_Znth; rewrite p3952_length_replace_nth; exact Hr. }
  assert (Hsucc := p3952_stack_succ (replace_Znth depth variable sv)
    (replace_Znth depth rank sr) depth Hdepth Hv' Hr').
  rewrite Hsucc.
  rewrite p3952_at_replace_same by assumption.
  rewrite p3952_at_replace_same by assumption.
  rewrite p3952_stack_replace_prefix by assumption.
  reflexivity.
Qed.

Lemma p3952_Zeqb_comm (a b : Z) : (a =? b) = (b =? a).
Proof.
  destruct (a =? b) eqn:Hab.
  - assert (Hba : b =? a = true) by (apply Z.eqb_eq; symmetry; apply Z.eqb_eq; exact Hab).
    rewrite Hba; reflexivity.
  - destruct (b =? a) eqn:Hba; [| reflexivity].
    assert (Hab' : a =? b = true) by (apply Z.eqb_eq; symmetry; apply Z.eqb_eq; exact Hba).
    rewrite Hab' in Hab; discriminate.
Qed.

Lemma p3952_existsb_eqb_comm (xs : list Z) (key : Z) :
  existsb (Z.eqb key) xs = existsb (fun x => x =? key) xs.
Proof.
  induction xs as [| x xs IH]; cbn.
  - reflexivity.
  - rewrite IH, p3952_Zeqb_comm; reflexivity.
Qed.

Lemma p3952_existsb_firstn_succ_gen (xs : list Z) (f : Z -> bool) (n : nat)
  (Hin : (n < length xs)%nat) :
  existsb f (firstn (S n) xs) = orb (existsb f (firstn n xs)) (f (nth n xs 0)).
Proof.
  revert xs Hin; induction n as [| n IH]; intros xs Hin.
  - destruct xs as [| x xs].
    + inversion Hin.
    + cbn. destruct (f x); reflexivity.
  - destruct xs as [| x xs].
    + inversion Hin.
    + simpl in Hin.
      change (orb (f x) (existsb f (firstn (S n) xs)) =
        orb (orb (f x) (existsb f (firstn n xs))) (f (nth n xs 0))).
      assert (Hin_tail : (n < length xs)%nat) by lia.
      rewrite (IH xs Hin_tail).
      rewrite orb_assoc; reflexivity.
Qed.

Lemma p3952_stack_existsb_nat (sv sr : list Z) (n : nat) (key : Z)
  (Hv : (n < length sv)%nat) (Hr : (n < length sr)%nat) :
  existsb (fun frame => fst frame =? key)
    (rev (combine (firstn n sv) (firstn n sr))) =
  existsb (fun x => x =? key) (firstn n sv).
Proof.
  generalize dependent sr; generalize dependent sv.
  induction n as [| n IH]; intros sv Hv sr Hr.
  - cbn; reflexivity.
  - assert (Hv' : (n < length sv)%nat) by lia.
    assert (Hr' : (n < length sr)%nat) by lia.
    rewrite (p3952_stack_succ_nat sv sr n Hv' Hr').
    rewrite (p3952_existsb_firstn_succ_gen sv (fun x => x =? key) n Hv').
    cbn.
    rewrite (IH sv Hv' sr Hr').
    apply Bool.orb_comm.
Qed.

Lemma p3952_stack_not_contains (sv sr : list Z) (depth key : Z) :
  0 <= depth -> (Z.to_nat depth < length sv)%nat ->
  (Z.to_nat depth < length sr)%nat -> p3952_contains sv depth key = 0 ->
  existsb (fun frame => fst frame =? key) (p3952_stack sv sr depth) = false.
Proof.
  intros Hdepth Hv Hr Hc.
  assert (Hstack := p3952_stack_existsb_nat sv sr (Z.to_nat depth) key Hv Hr).
  unfold p3952_stack.
  unfold p3952_contains in Hc.
  destruct (existsb (Z.eqb key) (firstn (Z.to_nat depth) sv)) eqn:Hprefix.
  - inversion Hc.
  - rewrite Hstack.
    rewrite <- p3952_existsb_eqb_comm; exact Hprefix.
Qed.

Lemma p3952_rank_stack_zero (sv sr : list Z) :
  p3952_rank (p3952_stack sv sr 0) = 0.
Proof.
  unfold p3952_stack, p3952_rank; cbn; reflexivity.
Qed.

Lemma p3952_rank_stack_succ (sv sr : list Z) (depth : Z) :
  0 < depth -> (Z.to_nat (depth - 1) < length sv)%nat ->
  (Z.to_nat (depth - 1) < length sr)%nat ->
  p3952_rank (p3952_stack sv sr depth) = p3952_at sr (depth - 1).
Proof.
  intros Hd Hv Hr.
  rewrite p3952_stack_pop by assumption.
  unfold p3952_rank; reflexivity.
Qed.

Lemma p3952_run_none (vars lows highs : list Z) (fuel : nat) :
  p3952_run vars lows highs fuel None = None.
Proof.
  revert vars lows highs; induction fuel as [| fuel IH]; intros vars lows highs.
  - destruct vars; destruct lows; destruct highs; rewrite p3952_run_zero; reflexivity.
  - destruct vars as [| v vars].
    + simpl; reflexivity.
    + destruct lows as [| l lows].
      * simpl; reflexivity.
      * destruct highs as [| h highs].
        -- simpl; reflexivity.
        -- simpl; apply IH.
Qed.

Lemma p3952_run_bound_preserve (vars lows highs : list Z) (fuel : nat)
  (init_stack : list p3952_frame) (init_max : Z)
  (stack : list p3952_frame) (max : Z) :
  p3952_run vars lows highs fuel (Some (init_stack, init_max)) = Some (stack, max) ->
  (forall frame, In frame init_stack -> snd frame <= init_max) ->
  forall frame, In frame stack -> snd frame <= max.
Proof.
  revert vars lows highs init_stack init_max stack max; induction fuel as [| fuel IH];
    intros vars lows highs init_stack init_max stack max Hrun Hinit frame Hin.
  - rewrite p3952_run_zero in Hrun; inversion Hrun; subst stack; subst max;
      apply Hinit; exact Hin.
  - destruct vars as [| variable vars].
    + simpl in Hrun; inversion Hrun; subst stack; subst max; apply Hinit; exact Hin.
    + destruct lows as [| low lows].
      * simpl in Hrun; inversion Hrun; subst stack; subst max; apply Hinit; exact Hin.
      * destruct highs as [| high highs].
        -- simpl in Hrun; inversion Hrun; subst stack; subst max; apply Hinit; exact Hin.
        -- change (p3952_run vars lows highs fuel
             (p3952_step variable low high (Some (init_stack, init_max))) = Some (stack, max)) in Hrun.
           destruct (p3952_step variable low high (Some (init_stack, init_max))) as [[stack' max'] |] eqn:Hstep.
           ++ assert (Hstep_bound : forall fr, In fr stack' -> snd fr <= max').
              { unfold p3952_step in Hstep.
                destruct (variable =? -1) eqn:Hclose.
                - destruct init_stack as [| head_frame init_tail].
                  + inversion Hstep.
                  + cbn in Hstep; inversion Hstep; subst stack'; subst max'.
                    intros fr Hfr; apply Hinit; right; exact Hfr.
                - destruct (existsb (fun frame => fst frame =? variable) init_stack) eqn:Hduplicate.
                  + inversion Hstep.
                  + cbn in Hstep; inversion Hstep; subst stack'; subst max'.
                    intros fr Hfr; destruct Hfr as [Hfr | Hfr].
                    * subst fr; apply Z.le_max_r.
                    * assert (Hle := Hinit fr Hfr); lia. }
              exact (IH vars lows highs stack' max' stack max Hrun Hstep_bound frame Hin).
           ++ rewrite p3952_run_none in Hrun; inversion Hrun.
Qed.

Lemma p3952_top_rank_le_max (vars lows highs sv sr : list Z)
  (done depth maximum : Z) :
  p3952_prefix vars lows highs sv sr done depth maximum ->
  0 < depth -> depth <= done ->
  (Z.to_nat (depth - 1) < length sv)%nat ->
  (Z.to_nat (depth - 1) < length sr)%nat ->
  Znth (depth - 1) sr 0 <= maximum.
Proof.
  intros Hprefix Hdepth_pos Hdepth_done Hsv Hsr.
  unfold p3952_prefix in Hprefix; destruct Hprefix as [Hrun Hrange].
  assert (HstackPop := p3952_stack_pop sv sr depth Hdepth_pos Hsv Hsr).
  assert (HinitBound : forall frame, In frame (@nil p3952_frame) -> snd frame <= 0)
    by (intros frame Hframe; destruct Hframe).
  assert (HrunFrameLe := p3952_run_bound_preserve vars lows highs (Z.to_nat done)
    (@nil p3952_frame) 0 (p3952_stack sv sr depth) maximum Hrun HinitBound).
  assert (HinHead : In (p3952_at sv (depth - 1), p3952_at sr (depth - 1))
    (p3952_stack sv sr depth)) by (rewrite HstackPop; left; reflexivity).
  apply HrunFrameLe in HinHead; cbn in HinHead.
  rewrite p3952_at_Znth in HinHead; exact HinHead.
Qed.

Lemma p3952_stack_zero (sv sr : list Z) :
  p3952_stack sv sr 0 = @nil p3952_frame.
Proof.
  unfold p3952_stack; cbn; reflexivity.
Qed.

Lemma p3952_stack_nonempty (sv sr : list Z) (depth : Z) :
  0 < depth -> (Z.to_nat (depth - 1) < length sv)%nat ->
  (Z.to_nat (depth - 1) < length sr)%nat ->
  p3952_stack sv sr depth <> @nil p3952_frame.
Proof.
  intros Hdepth Hv Hr Heq.
  assert (Hpop := p3952_stack_pop sv sr depth Hdepth Hv Hr).
  rewrite Hpop in Heq; discriminate.
Qed.

Lemma p3952_stack_contains (sv sr : list Z) (depth key : Z) :
  0 <= depth -> (Z.to_nat depth < length sv)%nat ->
  (Z.to_nat depth < length sr)%nat -> p3952_contains sv depth key = 1 ->
  existsb (fun frame => fst frame =? key) (p3952_stack sv sr depth) = true.
Proof.
  intros Hdepth Hv Hr Hc.
  assert (Hstack := p3952_stack_existsb_nat sv sr (Z.to_nat depth) key Hv Hr).
  unfold p3952_stack; unfold p3952_contains in Hc.
  destruct (existsb (Z.eqb key) (firstn (Z.to_nat depth) sv)) eqn:Hprefix.
  - assert (Hprefix' : existsb (fun x => x =? key) (firstn (Z.to_nat depth) sv) = true).
    { rewrite <- p3952_existsb_eqb_comm; exact Hprefix. }
    rewrite Hstack, Hprefix'; reflexivity.
  - inversion Hc.
Qed.

Lemma p3952_run_stopped (vars lows highs : list Z) (fuel : nat)
  (state : option (list p3952_frame * Z)) :
  vars = @nil Z \/ lows = @nil Z \/ highs = @nil Z ->
  p3952_run vars lows highs fuel state = state.
Proof.
  intros Hstop. induction fuel as [| fuel IH].
  - rewrite p3952_run_zero; reflexivity.
  - destruct vars as [| v vars].
    + reflexivity.
    + destruct lows as [| l lows].
      * reflexivity.
      * destruct highs as [| h highs].
        -- reflexivity.
        -- exfalso; destruct Hstop as [Hbad | [Hbad | Hbad]]; discriminate.
Qed.

Lemma p3952_run_add (vars lows highs : list Z) (n k : nat)
  (state : option (list p3952_frame * Z)) :
  p3952_run vars lows highs (n + k) state =
  p3952_run (skipn n vars) (skipn n lows) (skipn n highs) k
    (p3952_run vars lows highs n state).
Proof.
  revert vars lows highs state. induction n as [| n IH]; intros vars lows highs state.
  - simpl; rewrite p3952_run_zero; reflexivity.
  - destruct vars as [| v vars].
    + simpl; destruct k; try rewrite p3952_run_zero; reflexivity.
    + destruct lows as [| l lows].
      * simpl; destruct k;
          [try rewrite p3952_run_zero; reflexivity |
           symmetry; apply p3952_run_stopped; right; left; reflexivity].
      * destruct highs as [| h highs].
        -- simpl; destruct k;
            [try rewrite p3952_run_zero; reflexivity |
             symmetry; apply p3952_run_stopped; right; right; reflexivity].
        -- simpl; apply IH.
Qed.

Lemma p3952_skipn_cons (xs : list Z) (n : nat) :
  (n < length xs)%nat ->
  skipn n xs = nth n xs 0 :: skipn (S n) xs.
Proof.
  revert xs; induction n as [| n IH]; intros xs Hin.
  - destruct xs as [| x xs]; simpl in Hin; [lia | reflexivity].
  - destruct xs as [| x xs]; simpl in Hin; [lia |].
    simpl; apply IH; lia.
Qed.

Lemma p3952_prefix_full_run (lines claimed done : Z)
  (vars lows highs sv sr : list Z) (depth maximum : Z) :
  p3952_input lines claimed vars lows highs -> done = lines ->
  p3952_prefix vars lows highs sv sr done depth maximum ->
  p3952_run vars lows highs (length vars) (Some (@nil p3952_frame, 0)) =
  Some (p3952_stack sv sr depth, maximum).
Proof.
  intros Hinput Hdone Hprefix; subst done.
  unfold p3952_prefix in Hprefix; destruct Hprefix as [Hrun Hrange].
  assert (Hinput_copy := Hinput); unfold p3952_input in Hinput_copy.
  destruct Hinput_copy as [Hlines [Hclaimed [Hlen_vars [Hlen_lows [Hlen_highs Hwellformed]]]]].
  assert (Hnat : Z.to_nat lines = length vars).
  { apply Nat2Z.inj; rewrite Z2Nat.id by lia; lia. }
  rewrite Hnat in Hrun; exact Hrun.
Qed.

Lemma p3952_result_empty_prefix (lines claimed done : Z)
  (vars lows highs sv sr : list Z) (depth maximum : Z) :
  p3952_input lines claimed vars lows highs -> done = lines -> depth = 0 ->
  p3952_prefix vars lows highs sv sr done depth maximum ->
  p3952_result vars lows highs claimed =
  if maximum =? claimed then 1 else 0.
Proof.
  intros Hinput Hdone Hdepth Hprefix; subst depth.
  assert (HrunFull := p3952_prefix_full_run lines claimed done vars lows highs sv sr 0 maximum
    Hinput Hdone Hprefix).
  unfold p3952_result; rewrite HrunFull, p3952_stack_zero; reflexivity.
Qed.

Lemma p3952_result_none_from_prefix (lines claimed done : Z)
  (vars lows highs sv sr : list Z) (depth maximum : Z) :
  p3952_input lines claimed vars lows highs -> 0 <= done -> done < lines ->
  p3952_prefix vars lows highs sv sr done depth maximum ->
  p3952_step (p3952_at vars done) (p3952_at lows done) (p3952_at highs done)
    (Some (p3952_stack sv sr depth, maximum)) = None ->
  p3952_result vars lows highs claimed = -1.
Proof.
  intros Hinput Hdone_lo Hdone_hi Hprefix Hstep.
  unfold p3952_prefix in Hprefix; destruct Hprefix as [Hrun Hrange].
  destruct (p3952_input_indices lines claimed done vars lows highs Hinput Hdone_lo Hdone_hi)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hinput_copy := Hinput); unfold p3952_input in Hinput_copy.
  destruct Hinput_copy as [Hlines [Hclaimed_p [Hlen_vars [Hlen_lows [Hlen_highs Hwellformed]]]]].
  assert (Hlen_v_nat : length vars = Z.to_nat lines).
  { apply Nat2Z.inj; rewrite Z2Nat.id by lia; lia. }
  assert (Hn_lt : (Z.to_nat done < length vars)%nat).
  { rewrite Hlen_v_nat; apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite Z2Nat.id by lia;
      exact Hdone_hi. }
  assert (Hfuel : (Z.to_nat done + (length vars - Z.to_nat done))%nat = length vars) by lia.
  assert (Hsplit := p3952_run_add vars lows highs (Z.to_nat done)
    (length vars - Z.to_nat done) (Some (@nil p3952_frame, 0))).
  rewrite Hfuel in Hsplit.
  unfold p3952_result; rewrite Hsplit; rewrite Hrun.
  assert (Hkpos : (0 < length vars - Z.to_nat done)%nat) by lia.
  destruct ((length vars - Z.to_nat done)%nat) as [| k]; [lia |].
  rewrite (p3952_skipn_cons vars (Z.to_nat done) Hin_v).
  rewrite (p3952_skipn_cons lows (Z.to_nat done) Hin_l).
  rewrite (p3952_skipn_cons highs (Z.to_nat done) Hin_h).
  cbn [p3952_run].
  assert (Hnth_v : nth (Z.to_nat done) vars 0 = p3952_at vars done)
    by (unfold p3952_at; reflexivity).
  assert (Hnth_l : nth (Z.to_nat done) lows 0 = p3952_at lows done)
    by (unfold p3952_at; reflexivity).
  assert (Hnth_h : nth (Z.to_nat done) highs 0 = p3952_at highs done)
    by (unfold p3952_at; reflexivity).
  rewrite Hnth_v, Hnth_l, Hnth_h, Hstep.
  rewrite p3952_run_none.
  reflexivity.
Qed.

Lemma p3952_prefix_pop (vars lows highs sv sr : list Z)
  (done depth maximum : Z)
  (Hdone : 0 <= done)
  (Hv : (Z.to_nat done < length vars)%nat)
  (Hl : (Z.to_nat done < length lows)%nat)
  (Hh : (Z.to_nat done < length highs)%nat)
  (Hdepth : 0 < depth)
  (Hsv : (Z.to_nat (depth - 1) < length sv)%nat)
  (Hsr : (Z.to_nat (depth - 1) < length sr)%nat)
  (Hvar : p3952_at vars done = -1)
  (Hprefix : p3952_prefix vars lows highs sv sr done depth maximum) :
  p3952_prefix vars lows highs sv sr (done + 1) (depth - 1) maximum.
Proof.
  unfold p3952_prefix in Hprefix |- *.
  destruct Hprefix as [Hrun Hrange]. split.
  - rewrite (p3952_run_succ vars lows highs done
      (Some (@nil p3952_frame, 0)) Hdone Hv Hl Hh).
    rewrite Hrun, Hvar.
    assert (Hpop := p3952_stack_pop sv sr depth Hdepth Hsv Hsr).
    rewrite Hpop.
    unfold p3952_step; cbn; reflexivity.
  - intros i Hi; apply Hrange; lia.
Qed.

Lemma p3952_prefix_range_update (sv sr : list Z) (depth variable rank : Z) :
  0 <= depth ->
  (Z.to_nat depth < length sv)%nat -> (Z.to_nat depth < length sr)%nat ->
  (forall i, 0 <= i < depth -> 0 <= p3952_at sv i < 26 /\ -1 <= p3952_at sr i <= 100) ->
  0 <= variable < 26 -> -1 <= rank <= 100 ->
  forall i, 0 <= i < depth + 1 ->
    0 <= p3952_at (replace_Znth depth variable sv) i < 26 /\
    -1 <= p3952_at (replace_Znth depth rank sr) i <= 100.
Proof.
  intros Hdepth Hsv Hsr Hrange Hvar Hrank i Hi.
  assert (Hcase : i < depth \/ i = depth) by lia.
  destruct Hcase as [Hlt | Heq].
  - assert (Hiv : (Z.to_nat i < length sv)%nat).
    { apply Nat.lt_trans with (Z.to_nat depth).
      + apply Z2Nat.inj_lt; lia.
      + exact Hsv. }
    assert (Hir : (Z.to_nat i < length sr)%nat).
    { apply Nat.lt_trans with (Z.to_nat depth).
      + apply Z2Nat.inj_lt; lia.
      + exact Hsr. }
    specialize (Hrange i ltac:(lia)).
    split.
    + rewrite p3952_at_replace_diff with (j := depth) by lia; exact (proj1 Hrange).
    + rewrite p3952_at_replace_diff with (j := depth) by lia; exact (proj2 Hrange).
  - subst i. split.
    + rewrite p3952_at_replace_same by assumption; exact Hvar.
    + rewrite p3952_at_replace_same by assumption; exact Hrank.
Qed.

Lemma p3952_prefix_push_from_step (vars lows highs sv sr : list Z)
  (done depth maximum variable rank newmax : Z)
  (Hdone : 0 <= done) (Hdepth : 0 <= depth)
  (Hv : (Z.to_nat done < length vars)%nat)
  (Hl : (Z.to_nat done < length lows)%nat)
  (Hh : (Z.to_nat done < length highs)%nat)
  (Hprefix : p3952_prefix vars lows highs sv sr done depth maximum)
  (Hstep : p3952_step (p3952_at vars done) (p3952_at lows done) (p3952_at highs done)
      (Some (p3952_stack sv sr depth, maximum)) =
    Some (p3952_stack (replace_Znth depth variable sv) (replace_Znth depth rank sr) (depth + 1), newmax))
  (Hrange_new : forall i, 0 <= i < depth + 1 ->
    0 <= p3952_at (replace_Znth depth variable sv) i < 26 /\
    -1 <= p3952_at (replace_Znth depth rank sr) i <= 100) :
  p3952_prefix vars lows highs (replace_Znth depth variable sv)
    (replace_Znth depth rank sr) (done + 1) (depth + 1) newmax.
Proof.
  unfold p3952_prefix in Hprefix |- *; destruct Hprefix as [Hrun Hrange]; split.
  - rewrite (p3952_run_succ vars lows highs done
      (Some (@nil p3952_frame, 0)) Hdone Hv Hl Hh).
    rewrite Hrun; exact Hstep.
  - exact Hrange_new.
Qed.

Lemma proof_of_active_variable_entail_wit_1 : active_variable_entail_wit_1.
Proof.
  unfold active_variable_entail_wit_1. left. intros.
  qcp_fast_parts ltac:(cbn [p3952_contains]; try qcp_try_arith).
Qed.

Lemma proof_of_active_variable_entail_wit_2 : active_variable_entail_wit_2.
Proof.
  unfold active_variable_entail_wit_2. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars capacity values).
  Intros_p Hlen.
  assert (Hin_nat : (Z.to_nat scanned < length values)%nat).
  { apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct; lia. }
  assert (Hnth_pure : nth (Z.to_nat scanned) values 0 <> key).
  { change (nth (Z.to_nat scanned) values 0 <> key) in PreH1; exact PreH1. }
  assert (p3952_contains values (scanned + 1) key = 0) as Hcontains_next
    by exact (p3952_contains_succ values scanned key PreH7 Hin_nat PreH9 Hnth_pure).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith]).
Qed.

Lemma proof_of_active_variable_return_wit_1 : active_variable_return_wit_1.
Proof.
  unfold active_variable_return_wit_1. left. intros.
  assert (scanned = depth) by lia.
  subst scanned.
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith]).
Qed.

Lemma proof_of_active_variable_return_wit_2 : active_variable_return_wit_2.
Proof.
  unfold active_variable_return_wit_2. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars capacity values).
  Intros_p Hlen.
  assert (Hin_nat : (Z.to_nat scanned < length values)%nat).
  { apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct; lia. }
  change (nth (Z.to_nat scanned) values 0 = key) in PreH1.
  assert (Hcontains : 1 = p3952_contains values depth key).
  { symmetry; apply (p3952_contains_hit_ge values scanned depth key); try lia; assumption. }
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith]).
Qed.

Lemma proof_of_judge_complexity_safety_wit_30 : judge_complexity_safety_wit_30.
Proof.
  unfold judge_complexity_safety_wit_30. left. intros.
  unfold p3952_prefix in PreH21; destruct PreH21 as [_ Hrange].
  assert (Hidx : 0 <= depth - 1 < depth) by lia.
  specialize (Hrange (depth - 1) Hidx).
  destruct Hrange as [_ Hrank].
  destruct Hrank as [Hrank_lower Hrank_upper].
  rewrite p3952_at_Znth in Hrank_upper.
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_1 : judge_complexity_entail_wit_1.
Proof.
  unfold judge_complexity_entail_wit_1. left. intros.
  assert (Hinput := PreH1).
  unfold p3952_input in PreH1.
  destruct PreH1 as [Hlines_lo [Hclaimed [Hlen_vars [Hlen_lows [Hlen_highs Hwellformed]]]]].
  assert (Hprefix : p3952_prefix vs ls hs initial_vars initial_ranks 0 0 0).
  { unfold p3952_prefix.
    rewrite p3952_run_zero.
    unfold p3952_stack; simpl.
    split; [reflexivity | intros i Hi; lia]. }
  Exists initial_vars. Exists initial_ranks.
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_1 : judge_complexity_entail_wit_2_1.
Proof.
  unfold judge_complexity_entail_wit_2_1. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars lines sv); Intros_p Hlen_sv.
  prop_apply (IntArray.full_Zlength stack_ranks lines sr); Intros_p Hlen_sr.
  destruct (p3952_input_indices lines claimed done vs ls hs PreH4 PreH7 PreH3)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hvar_at : p3952_at vs done = -1) by exact (eq_trans Hat_v PreH2).
  assert (Hdepth_pos : 0 < depth) by lia.
  assert (Hstack_v : (Z.to_nat (depth - 1) < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat (depth - 1) < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hprefix_next : p3952_prefix vs ls hs sv sr (done + 1) (depth - 1) maximum)
    by exact (p3952_prefix_pop vs ls hs sv sr done depth maximum PreH7 Hin_v Hin_l Hin_h
      Hdepth_pos Hstack_v Hstack_r Hvar_at PreH13).
  Exists sv. Exists sr.
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
  reflexivity.
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_2 : judge_complexity_entail_wit_2_2.
Proof.
  unfold judge_complexity_entail_wit_2_2. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth depth (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines
    (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr));
    Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth depth (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth depth (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr) = Zlength sr).
    { replace (Zlength (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr)) with
        (Z.of_nat (length (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  destruct (p3952_input_indices lines claimed done vs ls hs PreH13 PreH16 PreH12)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hatv_ne : p3952_at vs done <> -1) by (rewrite Hat_v; exact PreH11).
  destruct (p3952_input_good_at lines claimed done vs ls hs PreH13 PreH16 PreH12 Hatv_ne)
    as [Hvar_good [Hvar_ne13 [Hlow_good Hhigh_good]]].
  assert (HvarZ_good : 0 <= Znth done vs 0 < 26) by (rewrite <- Hat_v; exact Hvar_good).
  assert (Hstack_v : (Z.to_nat depth < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat depth < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_prev_v : (Z.to_nat (depth - 1) < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_prev_r : (Z.to_nat (depth - 1) < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hcontains0 : p3952_contains sv depth (Znth done vs 0) = 0) by lia.
  assert (HdupStack := p3952_stack_not_contains sv sr depth (Znth done vs 0)
    PreH18 Hstack_v Hstack_r Hcontains0).
  assert (Hdepth_pos : 0 < depth) by lia.
  assert (HrankStack : p3952_rank (p3952_stack sv sr depth) = Znth (depth - 1) sr 0).
  { assert (Htmp := p3952_rank_stack_succ sv sr depth Hdepth_pos Hstack_prev_v Hstack_prev_r).
    rewrite p3952_at_Znth in Htmp; exact Htmp. }
  assert (HP := PreH22); unfold p3952_prefix in HP; destruct HP as [HrunOld HrangeOld].
  assert (Hpop := p3952_stack_pop sv sr depth Hdepth_pos Hstack_prev_v Hstack_prev_r).
  assert (HinitBound : forall fr, In fr (@nil p3952_frame) -> snd fr <= 0)
    by (intros fr Hfr; destruct Hfr).
  assert (HrunFrameLe := p3952_run_bound_preserve vs ls hs (Z.to_nat done)
    (@nil p3952_frame) 0 (p3952_stack sv sr depth) maximum HrunOld HinitBound).
  assert (HinHead : In (p3952_at sv (depth - 1), p3952_at sr (depth - 1))
    (p3952_stack sv sr depth)) by (rewrite Hpop; left; reflexivity).
  assert (Hrank_old_le_max : Znth (depth - 1) sr 0 <= maximum).
  { apply HrunFrameLe in HinHead; cbn in HinHead; rewrite p3952_at_Znth in HinHead; exact HinHead. }
  assert (Hrank_new_good : -1 <= Znth (depth - 1) sr 0 + 1 <= lines) by lia.
  assert (Hrank_new_good100 : -1 <= Znth (depth - 1) sr 0 + 1 <= 100) by lia.
  assert (Hrank_new_bound : Znth (depth - 1) sr 0 + 1 <= done + 1) by lia.
  assert (HstackPush := p3952_stack_push sv sr depth (Znth done vs 0)
    (Znth (depth - 1) sr 0 + 1) PreH18 Hstack_v Hstack_r).
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH11).
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr depth, maximum)) =
      Some (p3952_stack (replace_Znth depth (Znth done vs 0) sv)
        (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr) (depth + 1),
        Znth (depth - 1) sr 0 + 1)).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack, HrankStack.
    destruct (Znth (depth - 1) sr 0 <? 0) eqn:Houter;
      try (apply Z.ltb_lt in Houter; lia);
      try (apply Z.ltb_ge in Houter; lia).
    destruct (Znth done hs 0 <? Znth done ls 0) eqn:Hbad;
      try (apply Z.ltb_lt in Hbad; lia);
      try (apply Z.ltb_ge in Hbad; lia).
    destruct (Znth done ls 0 <? 100) eqn:Hlowlt;
      try (apply Z.ltb_lt in Hlowlt; lia);
      try (apply Z.ltb_ge in Hlowlt; lia).
    destruct (Znth done hs 0 =? 100) eqn:Hhigh;
      try (apply Z.eqb_eq in Hhigh; lia);
      try (apply Z.eqb_neq in Hhigh; lia).
    assert (Hmaxeq : Z.max maximum (Znth (depth - 1) sr 0 + 1) =
      Znth (depth - 1) sr 0 + 1) by lia.
    rewrite HstackPush; cbn; rewrite Hmaxeq; reflexivity. }
  assert (HrangeNew := p3952_prefix_range_update sv sr depth (Znth done vs 0)
    (Znth (depth - 1) sr 0 + 1) PreH18 Hstack_v Hstack_r HrangeOld
    HvarZ_good Hrank_new_good100).
  assert (HprefixNext := p3952_prefix_push_from_step vs ls hs sv sr done depth maximum
    (Znth done vs 0) (Znth (depth - 1) sr 0 + 1) (Znth (depth - 1) sr 0 + 1)
    PreH16 PreH18 Hin_v Hin_l Hin_h PreH22 Hstep HrangeNew).
  Exists (replace_Znth depth (Znth done vs 0) sv).
  Exists (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_3 : judge_complexity_entail_wit_2_3.
Proof.
  unfold judge_complexity_entail_wit_2_3. left. intros.
  assert (Hdepth0 : depth = 0) by lia; subst depth.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth 0 (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines (replace_Znth 0 (0 + 1) sr));
    Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth 0 (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth 0 (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth 0 (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth 0 (0 + 1) sr) = Zlength sr).
    { replace (Zlength (replace_Znth 0 (0 + 1) sr)) with
        (Z.of_nat (length (replace_Znth 0 (0 + 1) sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  destruct (p3952_input_indices lines claimed done vs ls hs PreH12 PreH15 PreH11)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hatv_ne : p3952_at vs done <> -1) by (rewrite Hat_v; exact PreH10).
  destruct (p3952_input_good_at lines claimed done vs ls hs PreH12 PreH15 PreH11 Hatv_ne)
    as [Hvar_good [Hvar_ne13 [Hlow_good Hhigh_good]]].
  assert (HvarZ_good : 0 <= Znth done vs 0 < 26) by (rewrite <- Hat_v; exact Hvar_good).
  assert (Hstack_v : (Z.to_nat 0 < length sv)%nat).
  { apply Nat2Z.inj_lt; cbn; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat 0 < length sr)%nat).
  { apply Nat2Z.inj_lt; cbn; rewrite <- Zlength_correct; lia. }
  assert (Hcontains0 : p3952_contains sv 0 (Znth done vs 0) = 0) by lia.
  assert (HdupStack := p3952_stack_not_contains sv sr 0 (Znth done vs 0)
    ltac:(lia) Hstack_v Hstack_r Hcontains0).
  assert (HrankStack : p3952_rank (p3952_stack sv sr 0) = 0)
    by apply p3952_rank_stack_zero.
  assert (HP := PreH21); unfold p3952_prefix in HP; destruct HP as [HrunOld HrangeOld].
  assert (Hrank_good : -1 <= 0 + 1 <= 100) by lia.
  assert (Hrank_bound : 0 + 1 <= done + 1) by lia.
  assert (HstackPush := p3952_stack_push sv sr 0 (Znth done vs 0) (0 + 1)
    ltac:(lia) Hstack_v Hstack_r).
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH10).
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr 0, maximum)) =
      Some (p3952_stack (replace_Znth 0 (Znth done vs 0) sv)
        (replace_Znth 0 (0 + 1) sr) (0 + 1), 0 + 1)).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack, HrankStack.
    destruct (Znth done hs 0 <? Znth done ls 0) eqn:Hbad;
      try (apply Z.ltb_lt in Hbad; lia);
      try (apply Z.ltb_ge in Hbad; lia).
    destruct (Znth done ls 0 <? 100) eqn:Hlowlt;
      try (apply Z.ltb_lt in Hlowlt; lia);
      try (apply Z.ltb_ge in Hlowlt; lia).
    destruct (Znth done hs 0 =? 100) eqn:Hhigh;
      try (apply Z.eqb_eq in Hhigh; lia);
      try (apply Z.eqb_neq in Hhigh; lia).
    assert (Hmaxeq : Z.max maximum 1 = 1) by lia.
    rewrite HstackPush; cbn; rewrite Hmaxeq; reflexivity. }
  assert (HrangeNew := p3952_prefix_range_update sv sr 0 (Znth done vs 0)
    (0 + 1) ltac:(lia) Hstack_v Hstack_r HrangeOld HvarZ_good Hrank_good).
  assert (HprefixNext := p3952_prefix_push_from_step vs ls hs sv sr done 0 maximum
    (Znth done vs 0) (0 + 1) (0 + 1) PreH15 ltac:(lia) Hin_v Hin_l Hin_h PreH21 Hstep HrangeNew).
  Exists (replace_Znth 0 (Znth done vs 0) sv).
  Exists (replace_Znth 0 (0 + 1) sr).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_4 : judge_complexity_entail_wit_2_4.
Proof.
  unfold judge_complexity_entail_wit_2_4. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth depth (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines
    (replace_Znth depth (Znth (depth - 1) sr 0) sr)); Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth depth (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth depth (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth (depth - 1) sr 0) sr) = Zlength sr).
    { replace (Zlength (replace_Znth depth (Znth (depth - 1) sr 0) sr)) with
        (Z.of_nat (length (replace_Znth depth (Znth (depth - 1) sr 0) sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hstack_prev_v : (Z.to_nat (depth - 1) < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_prev_r : (Z.to_nat (depth - 1) < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hdepth_pos : 0 < depth) by lia.
  assert (Hrank_le := p3952_top_rank_le_max vs ls hs sv sr done depth maximum
    PreH21 Hdepth_pos PreH18 Hstack_prev_v Hstack_prev_r).
  lia.
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_5 : judge_complexity_entail_wit_2_5.
Proof.
  unfold judge_complexity_entail_wit_2_5. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth depth (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines
    (replace_Znth depth (Znth (depth - 1) sr 0) sr)); Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth depth (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth depth (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth (depth - 1) sr 0) sr) = Zlength sr).
    { replace (Zlength (replace_Znth depth (Znth (depth - 1) sr 0) sr)) with
        (Z.of_nat (length (replace_Znth depth (Znth (depth - 1) sr 0) sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hstack_prev_v : (Z.to_nat (depth - 1) < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_prev_r : (Z.to_nat (depth - 1) < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hdepth_pos : 0 < depth) by lia.
  assert (Hrank_le := p3952_top_rank_le_max vs ls hs sv sr done depth maximum
    PreH22 Hdepth_pos PreH19 Hstack_prev_v Hstack_prev_r).
  lia.
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_6 : judge_complexity_entail_wit_2_6.
Proof.
  unfold judge_complexity_entail_wit_2_6. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth depth (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines (replace_Znth depth (-1) sr));
    Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth depth (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth depth (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth depth (-1) sr) = Zlength sr).
    { replace (Zlength (replace_Znth depth (-1) sr)) with
        (Z.of_nat (length (replace_Znth depth (-1) sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  destruct (p3952_input_indices lines claimed done vs ls hs PreH10 PreH13 PreH9)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hatv_ne : p3952_at vs done <> -1) by (rewrite Hat_v; exact PreH8).
  destruct (p3952_input_good_at lines claimed done vs ls hs PreH10 PreH13 PreH9 Hatv_ne)
    as [Hvar_good [Hvar_ne13 [Hlow_good Hhigh_good]]].
  assert (HvarZ_good : 0 <= Znth done vs 0 < 26) by (rewrite <- Hat_v; exact Hvar_good).
  assert (Hdepth_pos : 0 < depth) by lia.
  assert (Hstack_prev_v : (Z.to_nat (depth - 1) < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_prev_r : (Z.to_nat (depth - 1) < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_v : (Z.to_nat depth < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat depth < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hcontains0 : p3952_contains sv depth (Znth done vs 0) = 0) by lia.
  assert (HdupStack := p3952_stack_not_contains sv sr depth (Znth done vs 0)
    PreH15 Hstack_v Hstack_r Hcontains0).
  assert (HrankStack : p3952_rank (p3952_stack sv sr depth) = Znth (depth - 1) sr 0).
  { assert (Htmp := p3952_rank_stack_succ sv sr depth Hdepth_pos Hstack_prev_v Hstack_prev_r).
    rewrite p3952_at_Znth in Htmp; exact Htmp. }
  assert (HP := PreH19); unfold p3952_prefix in HP; destruct HP as [HrunOld HrangeOld].
  assert (Hrank_good : -1 <= -1 <= 100) by lia.
  assert (HstackPush := p3952_stack_push sv sr depth (Znth done vs 0) (-1)
    PreH15 Hstack_v Hstack_r).
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH8).
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr depth, maximum)) =
      Some (p3952_stack (replace_Znth depth (Znth done vs 0) sv)
        (replace_Znth depth (-1) sr) (depth + 1), maximum)).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack, HrankStack.
    assert (Hout : (Znth (depth - 1) sr 0 <? 0) = true) by (apply Z.ltb_lt; exact PreH2).
    rewrite Hout; cbn.
    assert (Hmaxeq : Z.max maximum (-1) = maximum) by lia.
    rewrite HstackPush; cbn; rewrite Hmaxeq; reflexivity. }
  assert (HrangeNew := p3952_prefix_range_update sv sr depth (Znth done vs 0) (-1)
    PreH15 Hstack_v Hstack_r HrangeOld HvarZ_good Hrank_good).
  assert (HprefixNext := p3952_prefix_push_from_step vs ls hs sv sr done depth maximum
    (Znth done vs 0) (-1) maximum PreH13 PreH15 Hin_v Hin_l Hin_h PreH19 Hstep HrangeNew).
  Exists (replace_Znth depth (Znth done vs 0) sv).
  Exists (replace_Znth depth (-1) sr).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_7 : judge_complexity_entail_wit_2_7.
Proof.
  unfold judge_complexity_entail_wit_2_7. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth depth (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines (replace_Znth depth (-1) sr));
    Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth depth (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth depth (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth depth (-1) sr) = Zlength sr).
    { replace (Zlength (replace_Znth depth (-1) sr)) with
        (Z.of_nat (length (replace_Znth depth (-1) sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  destruct (p3952_input_indices lines claimed done vs ls hs PreH11 PreH14 PreH10)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hatv_ne : p3952_at vs done <> -1) by (rewrite Hat_v; exact PreH9).
  destruct (p3952_input_good_at lines claimed done vs ls hs PreH11 PreH14 PreH10 Hatv_ne)
    as [Hvar_good [Hvar_ne13 [Hlow_good Hhigh_good]]].
  assert (HvarZ_good : 0 <= Znth done vs 0 < 26) by (rewrite <- Hat_v; exact Hvar_good).
  assert (Hdepth_pos : 0 < depth) by lia.
  assert (Hstack_prev_v : (Z.to_nat (depth - 1) < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_prev_r : (Z.to_nat (depth - 1) < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_v : (Z.to_nat depth < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat depth < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hcontains0 : p3952_contains sv depth (Znth done vs 0) = 0) by lia.
  assert (HdupStack := p3952_stack_not_contains sv sr depth (Znth done vs 0)
    PreH16 Hstack_v Hstack_r Hcontains0).
  assert (HrankStack : p3952_rank (p3952_stack sv sr depth) = Znth (depth - 1) sr 0).
  { assert (Htmp := p3952_rank_stack_succ sv sr depth Hdepth_pos Hstack_prev_v Hstack_prev_r).
    rewrite p3952_at_Znth in Htmp; exact Htmp. }
  assert (HP := PreH20); unfold p3952_prefix in HP; destruct HP as [HrunOld HrangeOld].
  assert (Hrank_good : -1 <= -1 <= 100) by lia.
  assert (HstackPush := p3952_stack_push sv sr depth (Znth done vs 0) (-1)
    PreH16 Hstack_v Hstack_r).
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH9).
  assert (Htop_ge0 : 0 <= Znth (depth - 1) sr 0) by lia.
  assert (Hbad_lt : Znth done hs 0 < Znth done ls 0) by lia.
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr depth, maximum)) =
      Some (p3952_stack (replace_Znth depth (Znth done vs 0) sv)
        (replace_Znth depth (-1) sr) (depth + 1), maximum)).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack, HrankStack.
    assert (Hout : (Znth (depth - 1) sr 0 <? 0) = false) by (apply Z.ltb_ge; exact Htop_ge0).
    assert (Hbad : (Znth done hs 0 <? Znth done ls 0) = true) by (apply Z.ltb_lt; exact Hbad_lt).
    rewrite Hout, Hbad; cbn.
    assert (Hmaxeq : Z.max maximum (-1) = maximum) by lia.
    rewrite HstackPush; cbn; rewrite Hmaxeq; reflexivity. }
  assert (HrangeNew := p3952_prefix_range_update sv sr depth (Znth done vs 0) (-1)
    PreH16 Hstack_v Hstack_r HrangeOld HvarZ_good Hrank_good).
  assert (HprefixNext := p3952_prefix_push_from_step vs ls hs sv sr done depth maximum
    (Znth done vs 0) (-1) maximum PreH14 PreH16 Hin_v Hin_l Hin_h PreH20 Hstep HrangeNew).
  Exists (replace_Znth depth (Znth done vs 0) sv).
  Exists (replace_Znth depth (-1) sr).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_8 : judge_complexity_entail_wit_2_8.
Proof.
  unfold judge_complexity_entail_wit_2_8. left. intros.
  assert (Hdepth0 : depth = 0) by lia; subst depth.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth 0 (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines (replace_Znth 0 (-1) sr));
    Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth 0 (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth 0 (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth 0 (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth 0 (-1) sr) = Zlength sr).
    { replace (Zlength (replace_Znth 0 (-1) sr)) with
        (Z.of_nat (length (replace_Znth 0 (-1) sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  destruct (p3952_input_indices lines claimed done vs ls hs PreH10 PreH13 PreH9)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hatv_ne : p3952_at vs done <> -1) by (rewrite Hat_v; exact PreH8).
  destruct (p3952_input_good_at lines claimed done vs ls hs PreH10 PreH13 PreH9 Hatv_ne)
    as [Hvar_good [Hvar_ne13 [Hlow_good Hhigh_good]]].
  assert (HvarZ_good : 0 <= Znth done vs 0 < 26) by (rewrite <- Hat_v; exact Hvar_good).
  assert (Hstack_v : (Z.to_nat 0 < length sv)%nat).
  { apply Nat2Z.inj_lt; cbn; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat 0 < length sr)%nat).
  { apply Nat2Z.inj_lt; cbn; rewrite <- Zlength_correct; lia. }
  assert (Hcontains0 : p3952_contains sv 0 (Znth done vs 0) = 0) by lia.
  assert (HdupStack := p3952_stack_not_contains sv sr 0 (Znth done vs 0)
    ltac:(lia) Hstack_v Hstack_r Hcontains0).
  assert (HrankStack : p3952_rank (p3952_stack sv sr 0) = 0)
    by apply p3952_rank_stack_zero.
  assert (HP := PreH19); unfold p3952_prefix in HP; destruct HP as [HrunOld HrangeOld].
  assert (Hrank_good : -1 <= -1 <= 100) by lia.
  assert (HstackPush := p3952_stack_push sv sr 0 (Znth done vs 0) (-1)
    ltac:(lia) Hstack_v Hstack_r).
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH8).
  assert (Hbad_lt : Znth done hs 0 < Znth done ls 0) by lia.
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr 0, maximum)) =
      Some (p3952_stack (replace_Znth 0 (Znth done vs 0) sv)
        (replace_Znth 0 (-1) sr) (0 + 1), maximum)).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack, HrankStack.
    rewrite HstackPush.
    assert (Hout : (0 <? 0) = false) by reflexivity.
    assert (Hbad : (Znth done hs 0 <? Znth done ls 0) = true) by (apply Z.ltb_lt; exact Hbad_lt).
    rewrite Hout, Hbad; cbn.
    assert (Hmaxeq : Z.max maximum (-1) = maximum) by lia.
    rewrite Hmaxeq; reflexivity. }
  assert (HrangeNew := p3952_prefix_range_update sv sr 0 (Znth done vs 0) (-1)
    ltac:(lia) Hstack_v Hstack_r HrangeOld HvarZ_good Hrank_good).
  assert (HprefixNext := p3952_prefix_push_from_step vs ls hs sv sr done 0 maximum
    (Znth done vs 0) (-1) maximum PreH13 ltac:(lia) Hin_v Hin_l Hin_h PreH19 Hstep HrangeNew).
  Exists (replace_Znth 0 (Znth done vs 0) sv).
  Exists (replace_Znth 0 (-1) sr).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_9 : judge_complexity_entail_wit_2_9.
Proof.
  unfold judge_complexity_entail_wit_2_9. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth depth (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines
    (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr)); Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth depth (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth depth (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr) = Zlength sr).
    { replace (Zlength (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr)) with
        (Z.of_nat (length (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  destruct (p3952_input_indices lines claimed done vs ls hs PreH13 PreH16 PreH12)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hatv_ne : p3952_at vs done <> -1) by (rewrite Hat_v; exact PreH11).
  destruct (p3952_input_good_at lines claimed done vs ls hs PreH13 PreH16 PreH12 Hatv_ne)
    as [Hvar_good [Hvar_ne13 [Hlow_good Hhigh_good]]].
  assert (HvarZ_good : 0 <= Znth done vs 0 < 26) by (rewrite <- Hat_v; exact Hvar_good).
  assert (Hdepth_pos : 0 < depth) by lia.
  assert (Hstack_prev_v : (Z.to_nat (depth - 1) < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_prev_r : (Z.to_nat (depth - 1) < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_v : (Z.to_nat depth < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat depth < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hcontains0 : p3952_contains sv depth (Znth done vs 0) = 0) by lia.
  assert (HdupStack := p3952_stack_not_contains sv sr depth (Znth done vs 0)
    PreH18 Hstack_v Hstack_r Hcontains0).
  assert (HrankStack : p3952_rank (p3952_stack sv sr depth) = Znth (depth - 1) sr 0).
  { assert (Htmp := p3952_rank_stack_succ sv sr depth Hdepth_pos Hstack_prev_v Hstack_prev_r).
    rewrite p3952_at_Znth in Htmp; exact Htmp. }
  assert (HP := PreH22); unfold p3952_prefix in HP; destruct HP as [HrunOld HrangeOld].
  assert (Htop_ge0 : 0 <= Znth (depth - 1) sr 0) by lia.
  assert (Hrank_good : -1 <= Znth (depth - 1) sr 0 + 1 <= 100) by lia.
  assert (HstackPush := p3952_stack_push sv sr depth (Znth done vs 0)
    (Znth (depth - 1) sr 0 + 1) PreH18 Hstack_v Hstack_r).
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH11).
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr depth, maximum)) =
      Some (p3952_stack (replace_Znth depth (Znth done vs 0) sv)
        (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr) (depth + 1), maximum)).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack, HrankStack.
    assert (Hout : (Znth (depth - 1) sr 0 <? 0) = false) by (apply Z.ltb_ge; exact Htop_ge0).
    assert (Hbad : (Znth done hs 0 <? Znth done ls 0) = false) by (apply Z.ltb_ge; exact PreH4).
    assert (Hlowlt : (Znth done ls 0 <? 100) = true) by (apply Z.ltb_lt; exact PreH3).
    assert (Hhigheq : (Znth done hs 0 =? 100) = true) by (apply Z.eqb_eq; exact PreH2).
    rewrite Hout, Hbad, Hlowlt, Hhigheq; cbn.
    assert (Hmaxeq : Z.max maximum (Znth (depth - 1) sr 0 + 1) = maximum) by lia.
    rewrite HstackPush; cbn; rewrite Hmaxeq; reflexivity. }
  assert (HrangeNew := p3952_prefix_range_update sv sr depth (Znth done vs 0)
    (Znth (depth - 1) sr 0 + 1) PreH18 Hstack_v Hstack_r HrangeOld HvarZ_good Hrank_good).
  assert (HprefixNext := p3952_prefix_push_from_step vs ls hs sv sr done depth maximum
    (Znth done vs 0) (Znth (depth - 1) sr 0 + 1) maximum
    PreH16 PreH18 Hin_v Hin_l Hin_h PreH22 Hstep HrangeNew).
  Exists (replace_Znth depth (Znth done vs 0) sv).
  Exists (replace_Znth depth (Znth (depth - 1) sr 0 + 1) sr).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_10 : judge_complexity_entail_wit_2_10.
Proof.
  unfold judge_complexity_entail_wit_2_10. left. intros.
  assert (Hdepth0 : depth = 0) by lia; subst depth.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth 0 (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines (replace_Znth 0 (0 + 1) sr));
    Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth 0 (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth 0 (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth 0 (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth 0 (0 + 1) sr) = Zlength sr).
    { replace (Zlength (replace_Znth 0 (0 + 1) sr)) with
        (Z.of_nat (length (replace_Znth 0 (0 + 1) sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  destruct (p3952_input_indices lines claimed done vs ls hs PreH12 PreH15 PreH11)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hatv_ne : p3952_at vs done <> -1) by (rewrite Hat_v; exact PreH10).
  destruct (p3952_input_good_at lines claimed done vs ls hs PreH12 PreH15 PreH11 Hatv_ne)
    as [Hvar_good [Hvar_ne13 [Hlow_good Hhigh_good]]].
  assert (HvarZ_good : 0 <= Znth done vs 0 < 26) by (rewrite <- Hat_v; exact Hvar_good).
  assert (Hstack_v : (Z.to_nat 0 < length sv)%nat).
  { apply Nat2Z.inj_lt; cbn; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat 0 < length sr)%nat).
  { apply Nat2Z.inj_lt; cbn; rewrite <- Zlength_correct; lia. }
  assert (Hcontains0 : p3952_contains sv 0 (Znth done vs 0) = 0) by lia.
  assert (HdupStack := p3952_stack_not_contains sv sr 0 (Znth done vs 0)
    ltac:(lia) Hstack_v Hstack_r Hcontains0).
  assert (HrankStack : p3952_rank (p3952_stack sv sr 0) = 0)
    by apply p3952_rank_stack_zero.
  assert (HP := PreH21); unfold p3952_prefix in HP; destruct HP as [HrunOld HrangeOld].
  assert (Hrank_good : -1 <= 0 + 1 <= 100) by lia.
  assert (HstackPush := p3952_stack_push sv sr 0 (Znth done vs 0) (0 + 1)
    ltac:(lia) Hstack_v Hstack_r).
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH10).
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr 0, maximum)) =
      Some (p3952_stack (replace_Znth 0 (Znth done vs 0) sv)
        (replace_Znth 0 (0 + 1) sr) (0 + 1), maximum)).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack, HrankStack.
    rewrite HstackPush.
    assert (Hout : (0 <? 0) = false) by reflexivity.
    assert (Hbad : (Znth done hs 0 <? Znth done ls 0) = false) by (apply Z.ltb_ge; exact PreH4).
    assert (Hlowlt : (Znth done ls 0 <? 100) = true) by (apply Z.ltb_lt; exact PreH3).
    assert (Hhigheq : (Znth done hs 0 =? 100) = true) by (apply Z.eqb_eq; exact PreH2).
    rewrite Hout, Hbad, Hlowlt, Hhigheq; cbn.
    assert (Hmaxeq : Z.max maximum 1 = maximum) by lia.
    rewrite Hmaxeq; reflexivity. }
  assert (HrangeNew := p3952_prefix_range_update sv sr 0 (Znth done vs 0) (0 + 1)
    ltac:(lia) Hstack_v Hstack_r HrangeOld HvarZ_good Hrank_good).
  assert (HprefixNext := p3952_prefix_push_from_step vs ls hs sv sr done 0 maximum
    (Znth done vs 0) (0 + 1) maximum PreH15 ltac:(lia) Hin_v Hin_l Hin_h PreH21 Hstep HrangeNew).
  Exists (replace_Znth 0 (Znth done vs 0) sv).
  Exists (replace_Znth 0 (0 + 1) sr).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_11 : judge_complexity_entail_wit_2_11.
Proof.
  unfold judge_complexity_entail_wit_2_11. left. intros.
  assert (Hdepth0 : depth = 0) by lia; subst depth.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth 0 (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines (replace_Znth 0 0 sr));
    Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth 0 (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth 0 (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth 0 (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth 0 0 sr) = Zlength sr).
    { replace (Zlength (replace_Znth 0 0 sr)) with
        (Z.of_nat (length (replace_Znth 0 0 sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  destruct (p3952_input_indices lines claimed done vs ls hs PreH11 PreH14 PreH10)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hatv_ne : p3952_at vs done <> -1) by (rewrite Hat_v; exact PreH9).
  destruct (p3952_input_good_at lines claimed done vs ls hs PreH11 PreH14 PreH10 Hatv_ne)
    as [Hvar_good [Hvar_ne13 [Hlow_good Hhigh_good]]].
  assert (HvarZ_good : 0 <= Znth done vs 0 < 26) by (rewrite <- Hat_v; exact Hvar_good).
  assert (Hstack_v : (Z.to_nat 0 < length sv)%nat).
  { apply Nat2Z.inj_lt; cbn; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat 0 < length sr)%nat).
  { apply Nat2Z.inj_lt; cbn; rewrite <- Zlength_correct; lia. }
  assert (Hcontains0 : p3952_contains sv 0 (Znth done vs 0) = 0) by lia.
  assert (HdupStack := p3952_stack_not_contains sv sr 0 (Znth done vs 0)
    ltac:(lia) Hstack_v Hstack_r Hcontains0).
  assert (HrankStack : p3952_rank (p3952_stack sv sr 0) = 0)
    by apply p3952_rank_stack_zero.
  assert (HP := PreH20); unfold p3952_prefix in HP; destruct HP as [HrunOld HrangeOld].
  assert (Hrank_good : -1 <= 0 <= 100) by lia.
  assert (HstackPush := p3952_stack_push sv sr 0 (Znth done vs 0) 0
    ltac:(lia) Hstack_v Hstack_r).
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH9).
  assert (Hlow_ge100 : 100 <= Znth done ls 0) by lia.
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr 0, maximum)) =
      Some (p3952_stack (replace_Znth 0 (Znth done vs 0) sv)
        (replace_Znth 0 0 sr) (0 + 1), maximum)).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack, HrankStack.
    rewrite HstackPush.
    assert (Hout : (0 <? 0) = false) by reflexivity.
    assert (Hbad : (Znth done hs 0 <? Znth done ls 0) = false) by (apply Z.ltb_ge; exact PreH3).
    assert (Hlowlt : (Znth done ls 0 <? 100) = false) by (apply Z.ltb_ge; exact Hlow_ge100).
    rewrite Hout, Hbad; cbn; rewrite Hlowlt; cbn.
    assert (Hmaxeq : Z.max maximum 0 = maximum) by lia.
    rewrite Hmaxeq; reflexivity. }
  assert (HrangeNew := p3952_prefix_range_update sv sr 0 (Znth done vs 0) 0
    ltac:(lia) Hstack_v Hstack_r HrangeOld HvarZ_good Hrank_good).
  assert (HprefixNext := p3952_prefix_push_from_step vs ls hs sv sr done 0 maximum
    (Znth done vs 0) 0 maximum PreH14 ltac:(lia) Hin_v Hin_l Hin_h PreH20 Hstep HrangeNew).
  Exists (replace_Znth 0 (Znth done vs 0) sv).
  Exists (replace_Znth 0 0 sr).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_12 : judge_complexity_entail_wit_2_12.
Proof.
  unfold judge_complexity_entail_wit_2_12. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth depth (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines
    (replace_Znth depth (Znth (depth - 1) sr 0) sr)); Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth depth (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth depth (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth (depth - 1) sr 0) sr) = Zlength sr).
    { replace (Zlength (replace_Znth depth (Znth (depth - 1) sr 0) sr)) with
        (Z.of_nat (length (replace_Znth depth (Znth (depth - 1) sr 0) sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  destruct (p3952_input_indices lines claimed done vs ls hs PreH12 PreH15 PreH11)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hatv_ne : p3952_at vs done <> -1) by (rewrite Hat_v; exact PreH10).
  destruct (p3952_input_good_at lines claimed done vs ls hs PreH12 PreH15 PreH11 Hatv_ne)
    as [Hvar_good [Hvar_ne13 [Hlow_good Hhigh_good]]].
  assert (HvarZ_good : 0 <= Znth done vs 0 < 26) by (rewrite <- Hat_v; exact Hvar_good).
  assert (Hdepth_pos : 0 < depth) by lia.
  assert (Hstack_prev_v : (Z.to_nat (depth - 1) < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_prev_r : (Z.to_nat (depth - 1) < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_v : (Z.to_nat depth < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat depth < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hcontains0 : p3952_contains sv depth (Znth done vs 0) = 0) by lia.
  assert (HdupStack := p3952_stack_not_contains sv sr depth (Znth done vs 0)
    PreH17 Hstack_v Hstack_r Hcontains0).
  assert (HrankStack : p3952_rank (p3952_stack sv sr depth) = Znth (depth - 1) sr 0).
  { assert (Htmp := p3952_rank_stack_succ sv sr depth Hdepth_pos Hstack_prev_v Hstack_prev_r).
    rewrite p3952_at_Znth in Htmp; exact Htmp. }
  assert (HP := PreH21); unfold p3952_prefix in HP; destruct HP as [HrunOld HrangeOld].
  assert (Htop_ge0 : 0 <= Znth (depth - 1) sr 0) by lia.
  assert (Hrank_good : -1 <= Znth (depth - 1) sr 0 <= 100) by lia.
  assert (HstackPush := p3952_stack_push sv sr depth (Znth done vs 0)
    (Znth (depth - 1) sr 0) PreH17 Hstack_v Hstack_r).
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH10).
  assert (Hlow_ge100 : 100 <= Znth done ls 0) by lia.
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr depth, maximum)) =
      Some (p3952_stack (replace_Znth depth (Znth done vs 0) sv)
        (replace_Znth depth (Znth (depth - 1) sr 0) sr) (depth + 1), maximum)).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack, HrankStack.
    rewrite HstackPush.
    assert (Hout : (Znth (depth - 1) sr 0 <? 0) = false) by (apply Z.ltb_ge; exact Htop_ge0).
    assert (Hbad : (Znth done hs 0 <? Znth done ls 0) = false) by (apply Z.ltb_ge; exact PreH3).
    assert (Hlowlt : (Znth done ls 0 <? 100) = false) by (apply Z.ltb_ge; exact Hlow_ge100).
    rewrite Hout, Hbad, Hlowlt; cbn.
    replace (Znth (depth - 1) sr 0 + 0) with (Znth (depth - 1) sr 0) by lia.
    assert (Hmaxeq : Z.max maximum (Znth (depth - 1) sr 0) = maximum) by lia.
    rewrite Hmaxeq; reflexivity. }
  assert (HrangeNew := p3952_prefix_range_update sv sr depth (Znth done vs 0)
    (Znth (depth - 1) sr 0) PreH17 Hstack_v Hstack_r HrangeOld HvarZ_good Hrank_good).
  assert (HprefixNext := p3952_prefix_push_from_step vs ls hs sv sr done depth maximum
    (Znth done vs 0) (Znth (depth - 1) sr 0) maximum
    PreH15 PreH17 Hin_v Hin_l Hin_h PreH21 Hstep HrangeNew).
  Exists (replace_Znth depth (Znth done vs 0) sv).
  Exists (replace_Znth depth (Znth (depth - 1) sr 0) sr).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_13 : judge_complexity_entail_wit_2_13.
Proof.
  unfold judge_complexity_entail_wit_2_13. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth depth (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines
    (replace_Znth depth (Znth (depth - 1) sr 0) sr)); Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth depth (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth depth (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth depth (Znth (depth - 1) sr 0) sr) = Zlength sr).
    { replace (Zlength (replace_Znth depth (Znth (depth - 1) sr 0) sr)) with
        (Z.of_nat (length (replace_Znth depth (Znth (depth - 1) sr 0) sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  destruct (p3952_input_indices lines claimed done vs ls hs PreH13 PreH16 PreH12)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hatv_ne : p3952_at vs done <> -1) by (rewrite Hat_v; exact PreH11).
  destruct (p3952_input_good_at lines claimed done vs ls hs PreH13 PreH16 PreH12 Hatv_ne)
    as [Hvar_good [Hvar_ne13 [Hlow_good Hhigh_good]]].
  assert (HvarZ_good : 0 <= Znth done vs 0 < 26) by (rewrite <- Hat_v; exact Hvar_good).
  assert (Hdepth_pos : 0 < depth) by lia.
  assert (Hstack_prev_v : (Z.to_nat (depth - 1) < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_prev_r : (Z.to_nat (depth - 1) < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_v : (Z.to_nat depth < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat depth < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hcontains0 : p3952_contains sv depth (Znth done vs 0) = 0) by lia.
  assert (HdupStack := p3952_stack_not_contains sv sr depth (Znth done vs 0)
    PreH18 Hstack_v Hstack_r Hcontains0).
  assert (HrankStack : p3952_rank (p3952_stack sv sr depth) = Znth (depth - 1) sr 0).
  { assert (Htmp := p3952_rank_stack_succ sv sr depth Hdepth_pos Hstack_prev_v Hstack_prev_r).
    rewrite p3952_at_Znth in Htmp; exact Htmp. }
  assert (HP := PreH22); unfold p3952_prefix in HP; destruct HP as [HrunOld HrangeOld].
  assert (Htop_ge0 : 0 <= Znth (depth - 1) sr 0) by lia.
  assert (Hrank_good : -1 <= Znth (depth - 1) sr 0 <= 100) by lia.
  assert (HstackPush := p3952_stack_push sv sr depth (Znth done vs 0)
    (Znth (depth - 1) sr 0) PreH18 Hstack_v Hstack_r).
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH11).
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr depth, maximum)) =
      Some (p3952_stack (replace_Znth depth (Znth done vs 0) sv)
        (replace_Znth depth (Znth (depth - 1) sr 0) sr) (depth + 1), maximum)).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack, HrankStack.
    rewrite HstackPush.
    assert (Hout : (Znth (depth - 1) sr 0 <? 0) = false) by (apply Z.ltb_ge; exact Htop_ge0).
    assert (Hbad : (Znth done hs 0 <? Znth done ls 0) = false) by (apply Z.ltb_ge; exact PreH4).
    assert (Hlowlt : (Znth done ls 0 <? 100) = true) by (apply Z.ltb_lt; exact PreH3).
    assert (Hhigheq : (Znth done hs 0 =? 100) = false) by (apply Z.eqb_neq; exact PreH2).
    rewrite Hout, Hbad, Hlowlt, Hhigheq; cbn.
    replace (Znth (depth - 1) sr 0 + 0) with (Znth (depth - 1) sr 0) by lia.
    assert (Hmaxeq : Z.max maximum (Znth (depth - 1) sr 0) = maximum) by lia.
    rewrite Hmaxeq; reflexivity. }
  assert (HrangeNew := p3952_prefix_range_update sv sr depth (Znth done vs 0)
    (Znth (depth - 1) sr 0) PreH18 Hstack_v Hstack_r HrangeOld HvarZ_good Hrank_good).
  assert (HprefixNext := p3952_prefix_push_from_step vs ls hs sv sr done depth maximum
    (Znth done vs 0) (Znth (depth - 1) sr 0) maximum
    PreH16 PreH18 Hin_v Hin_l Hin_h PreH22 Hstep HrangeNew).
  Exists (replace_Znth depth (Znth done vs 0) sv).
  Exists (replace_Znth depth (Znth (depth - 1) sr 0) sr).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_entail_wit_2_14 : judge_complexity_entail_wit_2_14.
Proof.
  unfold judge_complexity_entail_wit_2_14. left. intros.
  assert (Hdepth0 : depth = 0) by lia; subst depth.
  prop_apply (IntArray.full_Zlength stack_vars lines (replace_Znth 0 (Znth done vs 0) sv));
    Intros_p Hlen_sv_rep.
  prop_apply (IntArray.full_Zlength stack_ranks lines (replace_Znth 0 0 sr));
    Intros_p Hlen_sr_rep.
  assert (Hlen_sv : Zlength sv = lines).
  { assert (Hrep : Zlength (replace_Znth 0 (Znth done vs 0) sv) = Zlength sv).
    { replace (Zlength (replace_Znth 0 (Znth done vs 0) sv)) with
        (Z.of_nat (length (replace_Znth 0 (Znth done vs 0) sv))) by (symmetry; apply Zlength_correct).
      replace (Zlength sv) with (Z.of_nat (length sv)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  assert (Hlen_sr : Zlength sr = lines).
  { assert (Hrep : Zlength (replace_Znth 0 0 sr) = Zlength sr).
    { replace (Zlength (replace_Znth 0 0 sr)) with
        (Z.of_nat (length (replace_Znth 0 0 sr))) by (symmetry; apply Zlength_correct).
      replace (Zlength sr) with (Z.of_nat (length sr)) by (symmetry; apply Zlength_correct).
      unfold replace_Znth; rewrite p3952_length_replace_nth; reflexivity. }
    lia. }
  destruct (p3952_input_indices lines claimed done vs ls hs PreH12 PreH15 PreH11)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hatv_ne : p3952_at vs done <> -1) by (rewrite Hat_v; exact PreH10).
  destruct (p3952_input_good_at lines claimed done vs ls hs PreH12 PreH15 PreH11 Hatv_ne)
    as [Hvar_good [Hvar_ne13 [Hlow_good Hhigh_good]]].
  assert (HvarZ_good : 0 <= Znth done vs 0 < 26) by (rewrite <- Hat_v; exact Hvar_good).
  assert (Hstack_v : (Z.to_nat 0 < length sv)%nat).
  { apply Nat2Z.inj_lt; cbn; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat 0 < length sr)%nat).
  { apply Nat2Z.inj_lt; cbn; rewrite <- Zlength_correct; lia. }
  assert (Hcontains0 : p3952_contains sv 0 (Znth done vs 0) = 0) by lia.
  assert (HdupStack := p3952_stack_not_contains sv sr 0 (Znth done vs 0)
    ltac:(lia) Hstack_v Hstack_r Hcontains0).
  assert (HrankStack : p3952_rank (p3952_stack sv sr 0) = 0)
    by apply p3952_rank_stack_zero.
  assert (HP := PreH21); unfold p3952_prefix in HP; destruct HP as [HrunOld HrangeOld].
  assert (Hrank_good : -1 <= 0 <= 100) by lia.
  assert (HstackPush := p3952_stack_push sv sr 0 (Znth done vs 0) 0
    ltac:(lia) Hstack_v Hstack_r).
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH10).
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr 0, maximum)) =
      Some (p3952_stack (replace_Znth 0 (Znth done vs 0) sv)
        (replace_Znth 0 0 sr) (0 + 1), maximum)).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack, HrankStack.
    rewrite HstackPush.
    assert (Hout : (0 <? 0) = false) by reflexivity.
    assert (Hbad : (Znth done hs 0 <? Znth done ls 0) = false) by (apply Z.ltb_ge; exact PreH4).
    assert (Hlowlt : (Znth done ls 0 <? 100) = true) by (apply Z.ltb_lt; exact PreH3).
    assert (Hhigheq : (Znth done hs 0 =? 100) = false) by (apply Z.eqb_neq; exact PreH2).
    rewrite Hout, Hbad, Hlowlt, Hhigheq; cbn.
    assert (Hmaxeq : Z.max maximum 0 = maximum) by lia.
    rewrite Hmaxeq; reflexivity. }
  assert (HrangeNew := p3952_prefix_range_update sv sr 0 (Znth done vs 0) 0
    ltac:(lia) Hstack_v Hstack_r HrangeOld HvarZ_good Hrank_good).
  assert (HprefixNext := p3952_prefix_push_from_step vs ls hs sv sr done 0 maximum
    (Znth done vs 0) 0 maximum PreH15 ltac:(lia) Hin_v Hin_l Hin_h PreH21 Hstep HrangeNew).
  Exists (replace_Znth 0 (Znth done vs 0) sv).
  Exists (replace_Znth 0 0 sr).
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto]).
Qed.

Lemma proof_of_judge_complexity_return_wit_1 : judge_complexity_return_wit_1.
Proof.
  unfold judge_complexity_return_wit_1. left. intros.
  assert (Hdone : done = lines) by lia.
  assert (Hres := p3952_result_empty_prefix lines claimed done vs ls hs sv sr depth maximum
    PreH4 Hdone PreH2 PreH13).
  assert (Hres0 : 0 = p3952_result vs ls hs claimed).
  { rewrite Hres; assert (Hneq : (maximum =? claimed) = false)
      by (apply Z.eqb_neq; exact PreH1); rewrite Hneq; reflexivity. }
  Exists sv. Exists sr.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia]); reflexivity.
Qed.

Lemma proof_of_judge_complexity_return_wit_2 : judge_complexity_return_wit_2.
Proof.
  unfold judge_complexity_return_wit_2. left. intros.
  assert (Hdone : done = lines) by lia.
  assert (Hres := p3952_result_empty_prefix lines claimed done vs ls hs sv sr depth maximum
    PreH4 Hdone PreH2 PreH13).
  assert (Hres1 : 1 = p3952_result vs ls hs claimed).
  { rewrite Hres; assert (Heq : (maximum =? claimed) = true)
      by (apply Z.eqb_eq; exact PreH1); rewrite Heq; reflexivity. }
  Exists sv. Exists sr.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia]); reflexivity.
Qed.

Lemma proof_of_judge_complexity_return_wit_3 : judge_complexity_return_wit_3.
Proof.
  unfold judge_complexity_return_wit_3. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars lines sv); Intros_p Hlen_sv.
  prop_apply (IntArray.full_Zlength stack_ranks lines sr); Intros_p Hlen_sr.
  assert (Hdone : done = lines) by lia.
  assert (Hdepth_pos : 0 < depth) by lia.
  assert (Hstack_prev_v : (Z.to_nat (depth - 1) < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_prev_r : (Z.to_nat (depth - 1) < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hpop := p3952_stack_pop sv sr depth Hdepth_pos Hstack_prev_v Hstack_prev_r).
  assert (HrunFull := p3952_prefix_full_run lines claimed done vs ls hs sv sr depth maximum
    PreH3 Hdone PreH12).
  assert (Hres : -1 = p3952_result vs ls hs claimed).
  { unfold p3952_result; rewrite HrunFull, Hpop; reflexivity. }
  Exists sv. Exists sr.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia]); reflexivity.
Qed.

Lemma proof_of_judge_complexity_return_wit_4 : judge_complexity_return_wit_4.
Proof.
  unfold judge_complexity_return_wit_4. left. intros.
  prop_apply (IntArray.full_Zlength stack_vars lines sv); Intros_p Hlen_sv.
  prop_apply (IntArray.full_Zlength stack_ranks lines sr); Intros_p Hlen_sr.
  assert (Hstack_v : (Z.to_nat depth < length sv)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hstack_r : (Z.to_nat depth < length sr)%nat).
  { apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia. }
  assert (Hcontains1 : p3952_contains sv depth (Znth done vs 0) = 1) by lia.
  assert (HdupStack := p3952_stack_contains sv sr depth (Znth done vs 0)
    PreH12 Hstack_v Hstack_r Hcontains1).
  destruct (p3952_input_indices lines claimed done vs ls hs PreH7 PreH10 PreH6)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (HvarBool : (Znth done vs 0 =? -1) = false) by (apply Z.eqb_neq; exact PreH5).
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr depth, maximum)) = None).
  { unfold p3952_step; rewrite Hat_v, Hat_l, Hat_h, HvarBool, HdupStack; reflexivity. }
  assert (Hres : -1 = p3952_result vs ls hs claimed).
  { symmetry; exact (p3952_result_none_from_prefix lines claimed done vs ls hs sv sr
      depth maximum PreH7 PreH10 PreH6 PreH16 Hstep). }
  Exists sv. Exists sr.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia]); cancel.
Qed.

Lemma proof_of_judge_complexity_return_wit_5 : judge_complexity_return_wit_5.
Proof.
  unfold judge_complexity_return_wit_5. left. intros.
  assert (Hdepth0 : depth = 0) by exact PreH1; subst depth.
  destruct (p3952_input_indices lines claimed done vs ls hs PreH4 PreH7 PreH3)
    as [Hin_v [Hin_l [Hin_h [Hat_v [Hat_l Hat_h]]]]].
  assert (Hvar_at : p3952_at vs done = -1) by (rewrite Hat_v; exact PreH2).
  assert (Hstep : p3952_step (p3952_at vs done) (p3952_at ls done) (p3952_at hs done)
      (Some (p3952_stack sv sr 0, maximum)) = None).
  { unfold p3952_step; rewrite Hvar_at, p3952_stack_zero; reflexivity. }
  assert (Hres : -1 = p3952_result vs ls hs claimed).
  { symmetry; exact (p3952_result_none_from_prefix lines claimed done vs ls hs sv sr 0 maximum
      PreH4 PreH7 PreH3 PreH13 Hstep). }
  Exists sv. Exists sr.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia]); reflexivity.
Qed.

Module CheckedAutomaticObligations.

Ltac p3952_auto_intros :=
  repeat match goal with
  | [ |- forall _, _ ] => intro
  end.

Ltac p3952_auto_solve :=
  red;
  p3952_auto_intros;
  qcp_fast_parts ltac:(first [assumption | qcp_try_arith | int_auto | lia]).

Lemma proof_of_active_variable_safety_wit_1 : active_variable_safety_wit_1.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_active_variable_safety_wit_2 : active_variable_safety_wit_2.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_active_variable_safety_wit_3 : active_variable_safety_wit_3.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_active_variable_safety_wit_4 : active_variable_safety_wit_4.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_active_variable_safety_wit_5 : active_variable_safety_wit_5.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_active_variable_partial_solve_wit_1 : active_variable_partial_solve_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_vars scanned); try lia.
  instantiate (1 := 0).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_judge_complexity_safety_wit_1 : judge_complexity_safety_wit_1.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_2 : judge_complexity_safety_wit_2.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_3 : judge_complexity_safety_wit_3.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_4 : judge_complexity_safety_wit_4.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_5 : judge_complexity_safety_wit_5.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_6 : judge_complexity_safety_wit_6.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_7 : judge_complexity_safety_wit_7.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_8 : judge_complexity_safety_wit_8.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_9 : judge_complexity_safety_wit_9.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_10 : judge_complexity_safety_wit_10.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_11 : judge_complexity_safety_wit_11.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_12 : judge_complexity_safety_wit_12.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_13 : judge_complexity_safety_wit_13.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_14 : judge_complexity_safety_wit_14.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_15 : judge_complexity_safety_wit_15.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_16 : judge_complexity_safety_wit_16.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_17 : judge_complexity_safety_wit_17.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_18 : judge_complexity_safety_wit_18.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_19 : judge_complexity_safety_wit_19.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_20 : judge_complexity_safety_wit_20.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_21 : judge_complexity_safety_wit_21.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_22 : judge_complexity_safety_wit_22.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_23 : judge_complexity_safety_wit_23.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_24 : judge_complexity_safety_wit_24.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_25 : judge_complexity_safety_wit_25.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_26 : judge_complexity_safety_wit_26.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_27 : judge_complexity_safety_wit_27.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_28 : judge_complexity_safety_wit_28.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_29 : judge_complexity_safety_wit_29.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_31 : judge_complexity_safety_wit_31.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_32 : judge_complexity_safety_wit_32.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_33 : judge_complexity_safety_wit_33.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_34 : judge_complexity_safety_wit_34.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_35 : judge_complexity_safety_wit_35.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_36 : judge_complexity_safety_wit_36.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_37 : judge_complexity_safety_wit_37.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_38 : judge_complexity_safety_wit_38.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_39 : judge_complexity_safety_wit_39.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_40 : judge_complexity_safety_wit_40.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_41 : judge_complexity_safety_wit_41.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_42 : judge_complexity_safety_wit_42.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_43 : judge_complexity_safety_wit_43.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_44 : judge_complexity_safety_wit_44.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_45 : judge_complexity_safety_wit_45.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_46 : judge_complexity_safety_wit_46.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_47 : judge_complexity_safety_wit_47.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_48 : judge_complexity_safety_wit_48.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_49 : judge_complexity_safety_wit_49.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_50 : judge_complexity_safety_wit_50.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_51 : judge_complexity_safety_wit_51.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_52 : judge_complexity_safety_wit_52.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_53 : judge_complexity_safety_wit_53.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_54 : judge_complexity_safety_wit_54.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_55 : judge_complexity_safety_wit_55.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_56 : judge_complexity_safety_wit_56.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_57 : judge_complexity_safety_wit_57.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_58 : judge_complexity_safety_wit_58.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_59 : judge_complexity_safety_wit_59.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_60 : judge_complexity_safety_wit_60.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_61 : judge_complexity_safety_wit_61.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_62 : judge_complexity_safety_wit_62.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_63 : judge_complexity_safety_wit_63.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_64 : judge_complexity_safety_wit_64.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_65 : judge_complexity_safety_wit_65.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_66 : judge_complexity_safety_wit_66.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_67 : judge_complexity_safety_wit_67.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_68 : judge_complexity_safety_wit_68.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_69 : judge_complexity_safety_wit_69.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_70 : judge_complexity_safety_wit_70.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_71 : judge_complexity_safety_wit_71.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_72 : judge_complexity_safety_wit_72.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_73 : judge_complexity_safety_wit_73.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_74 : judge_complexity_safety_wit_74.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_75 : judge_complexity_safety_wit_75.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_76 : judge_complexity_safety_wit_76.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_77 : judge_complexity_safety_wit_77.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_78 : judge_complexity_safety_wit_78.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_79 : judge_complexity_safety_wit_79.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_80 : judge_complexity_safety_wit_80.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_81 : judge_complexity_safety_wit_81.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_82 : judge_complexity_safety_wit_82.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_83 : judge_complexity_safety_wit_83.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_84 : judge_complexity_safety_wit_84.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_85 : judge_complexity_safety_wit_85.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_86 : judge_complexity_safety_wit_86.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_87 : judge_complexity_safety_wit_87.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_88 : judge_complexity_safety_wit_88.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_safety_wit_89 : judge_complexity_safety_wit_89.
Proof.
  p3952_auto_solve.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_1 : judge_complexity_partial_solve_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i variables done); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | int_auto | lia] | idtac]
  end.
  cancel.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_2 : judge_complexity_partial_solve_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_3 : judge_complexity_partial_solve_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_ranks (depth - 1)); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_4 : judge_complexity_partial_solve_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i lower done); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_5 : judge_complexity_partial_solve_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i lower done); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_6 : judge_complexity_partial_solve_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i upper done); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_7 : judge_complexity_partial_solve_wit_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i upper done); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_8 : judge_complexity_partial_solve_wit_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_vars depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_9 : judge_complexity_partial_solve_wit_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_vars depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_10 : judge_complexity_partial_solve_wit_10.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_vars depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_11 : judge_complexity_partial_solve_wit_11.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_vars depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_12 : judge_complexity_partial_solve_wit_12.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_vars depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_13 : judge_complexity_partial_solve_wit_13.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_vars depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_14 : judge_complexity_partial_solve_wit_14.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_vars depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_15 : judge_complexity_partial_solve_wit_15.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_vars depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_16 : judge_complexity_partial_solve_wit_16.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_vars depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_17 : judge_complexity_partial_solve_wit_17.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_ranks depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_18 : judge_complexity_partial_solve_wit_18.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_ranks depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_19 : judge_complexity_partial_solve_wit_19.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_ranks depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_20 : judge_complexity_partial_solve_wit_20.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_ranks depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_21 : judge_complexity_partial_solve_wit_21.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_ranks depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_22 : judge_complexity_partial_solve_wit_22.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_ranks depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_23 : judge_complexity_partial_solve_wit_23.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_ranks depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_24 : judge_complexity_partial_solve_wit_24.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_ranks depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

Lemma proof_of_judge_complexity_partial_solve_wit_25 : judge_complexity_partial_solve_wit_25.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (IntArray.full_split_to_missing_i stack_ranks depth); try lia.
  instantiate (1 := 0).
  repeat lazymatch goal with
  | |- _ |-- ?A && ?B =>
      apply _derivable1_andp_intros;
      [apply dump_spatial_left; first [assumption | qcp_try_arith | lia] | idtac]
  end.
  sep_apply store_int_undef_store_int.
  entailer!.
Qed.

End CheckedAutomaticObligations.
