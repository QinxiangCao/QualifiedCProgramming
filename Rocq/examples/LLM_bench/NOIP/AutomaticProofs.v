From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

(* Simplify the verification condition and discharge the pure side conditions. *)
Ltac solve_pure_goal :=
  first [assumption | reflexivity | solve [lia] | solve [int_auto]
        | solve [eauto 3] | timeout 1 solve [nia]].

Ltac solve_entailment :=
  first [solve [apply _derivable1_andp_intros; solve_entailment]
        | solve [apply dump_spatial_left; solve_pure_goal]
        | solve [solve_pure_goal]
        | solve [cancel]
        | timeout 1 solve [entailer!; solve_pure_goal]].

Ltac solve_normalized_goal :=
  cbn [poly_store poly_undef_store];
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try subst;
  solve_entailment.

Ltac solve_vc :=
  try Unfold;
  first [solve [intros; solve_normalized_goal]
        | solve [left; intros; solve_normalized_goal]
        | solve [right; intros; solve_normalized_goal]
        | timeout 2 solve [LLM_pre_process ltac:(solve_pure_goal); solve_entailment]
        | timeout 2 solve [pre_process; entailer!; solve_pure_goal]
        | timeout 2 solve [right; pre_process; solve_entailment]].

(* Reuse the array library's certified split and merge rules under a frame. *)
Create HintDb noip_sublist.

Ltac normalize_array_goal :=
  cbn [poly_store poly_undef_store];
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try subst.

Ltac instantiate_index_bounds :=
  repeat match goal with
  | H : forall j : Z, (@?domain j -> @?fact j)%type
    |- context [Znth ?i ?elements ?default] =>
    let instance := eval cbv beta in (fact i) in
    tryif (match goal with _ : instance |- _ => idtac end)
      then fail
      else let premise := fresh in
           let conclusion := fresh in
           assert (premise : domain i) by lia;
           pose proof (H i premise) as conclusion;
           clear premise
  end.

Ltac solve_array_side_condition :=
  first [solve_pure_goal
        | solve [eauto 4 with noip_sublist; lia]
        | solve [intros; instantiate_index_bounds; repeat match goal with
                    H : _ /\ _ |- _ => destruct H end; intuition (try lia)]
        | solve [intuition (eauto 4 with noip_sublist; lia)]].

Ltac cancel_spatial_assertions :=
  first [solve [cancel] | solve [entailer!]
        | solve [rewrite ?Z.mul_assoc, ?Z.add_assoc; cancel]
        | solve [rewrite ?replace_Znth_Znth by lia; cancel]].

Ltac split_int_array :=
  match goal with |- ?lhs |-- ?rhs =>
    match lhs with context [IntArray.full ?p ?n ?xs] =>
      match rhs with context [IntArray.missing_i p ?i 0 n xs] =>
        sep_apply_l_atomic (IntArray.full_split_to_missing_i p i n xs 0);
        [ dump_pre_spatial; lia
        | first [cancel_spatial_assertions
                | sep_apply_l_atomic
                    (store_int_undef_store_int (p + i * sizeof (INT)) (Znth i xs 0));
                  cancel_spatial_assertions] ]
      end
    end
  end.

Ltac merge_int_array :=
  match goal with |- ?lhs |-- ?rhs =>
    match lhs with context [IntArray.missing_i ?p ?i 0 ?n ?xs] =>
      match rhs with
      | context [IntArray.full p n (replace_Znth i ?v xs)] =>
        sep_apply_l_atomic (IntArray.missing_i_merge_to_full p i n v xs);
        [ dump_pre_spatial; lia | cancel_spatial_assertions ]
      | context [IntArray.full p n xs] =>
        sep_apply_l_atomic (IntArray.missing_i_merge_to_full p i n (Znth i xs 0) xs);
        [ dump_pre_spatial; lia | rewrite replace_Znth_Znth by lia; cancel_spatial_assertions ]
      end
    end
  end.

Ltac split_int_array_row :=
  match goal with |- ?lhs |-- ?rhs =>
    match lhs with context [IntArray2.full ?p ?n ?m ?rows] =>
      match rhs with context [IntArray2.missing_i p ?i 0 n m rows] =>
        prop_apply (IntArray2.full_Zlength p n m rows); try Intros;
        sep_apply_l_atomic (IntArray2.full_split_to_missing_i p i n m rows);
        [ dump_pre_spatial; lia
        | repeat match goal with
          | |- context [Znth i rows ?d] =>
              first [ constr_eq d (@nil Z); fail 1
                    | rewrite (Znth_indep rows i d (@nil Z)) by lia ]
          end;
          change (IntArray2.ElemArray.full (IntArray2.row_addr p m i) m
                    (Znth i rows nil)) with
                  (IntArray.full (p + i * m * sizeof (INT)) m (Znth i rows nil));
          try rewrite !Z.mul_assoc;
          first [cancel_spatial_assertions | split_int_array] ]
      end
    end
  end.

Ltac solve_array_entailment :=
  first [solve [apply _derivable1_andp_intros; solve_array_entailment]
        | solve [apply dump_spatial_left; solve_array_side_condition]
        | solve [solve_array_side_condition]
        | solve [cancel_spatial_assertions]
        | solve [split_int_array]
        | solve [merge_int_array]
        | solve [split_int_array_row]].

Ltac solve_array_vc :=
  first [solve [intros; normalize_array_goal; solve_array_entailment]
        | solve [left; intros; normalize_array_goal; solve_array_entailment]
        | solve [right; intros; normalize_array_goal; solve_array_entailment]
        | timeout 3 solve [LLM_pre_process ltac:(solve_array_side_condition); solve_array_entailment]].
