theory mergesort
  imports MonadLib.StateRelMonad ListLib.Length "HOL-Library.Multiset"
begin

text \<open>The source products are left associated. All three-list states below
  are therefore written as ((xs,ys),zs), not HOL's right-associated triple.
  Multiset equality represents the source standard Permutation predicate; the
  source-constructor correspondence is proved below. It does not define merge.\<close>

type_synonym merge_state = "(int list \<times> int list) \<times> int list"

definition merge_body :: "merge_state \<Rightarrow> (merge_state,int list) CntOrBrk MONAD" where
  "merge_body = (\<lambda>((l1,l2),l3).
    case l1 of [] \<Rightarrow> StateRelMonad.ret (by_break (l3 @ l2))
    | x#xs \<Rightarrow> (case l2 of [] \<Rightarrow> StateRelMonad.ret (by_break (l3 @ l1))
      | y#ys \<Rightarrow> choice
        (StateRelMonad.bind (test' (x \<le> y)) (\<lambda>_. StateRelMonad.ret (by_continue ((xs,l2),l3@[x]))))
        (StateRelMonad.bind (test' (y \<le> x)) (\<lambda>_. StateRelMonad.ret (by_continue ((l1,ys),l3@[y]))))))"

definition merge_rel where "merge_rel l l0 = repeat_break merge_body ((l,l0),[])"
definition merge_from_mid_rel where "merge_from_mid_rel l1 l2 l3 = repeat_break merge_body ((l1,l2),l3)"

definition reversepair :: "(int list \<times> int list) \<Rightarrow> (int list \<times> int list) MONAD" where
  "reversepair = (\<lambda>(p,q). StateRelMonad.ret (q,p))"

definition split_rec_rel_f :: "(merge_state \<Rightarrow> (int list \<times> int list) MONAD) \<Rightarrow>
    merge_state \<Rightarrow> (int list \<times> int list) MONAD" where
  "split_rec_rel_f W = (\<lambda>((x,p),q). case x of [] \<Rightarrow> StateRelMonad.ret (p,q)
    | h#xs \<Rightarrow> StateRelMonad.bind (W ((xs,q),h#p)) reversepair)"

definition split_rec_rel' where
  "split_rec_rel' = SetsFixedpoints_Operations.Lfix Orderings.bot (\<lambda>T. SUP n. T n) split_rec_rel_f"
definition split_rec_rel where "split_rec_rel l1 l2 l3 = split_rec_rel' ((l1,l2),l3)"
definition split_rel where "split_rel x = split_rec_rel' ((x,[]),[])"

lemma split_rec_rel_unfold: "split_rec_rel' = split_rec_rel_f split_rec_rel'"
proof -
  have cont: "native_cont split_rec_rel_f"
    unfolding split_rec_rel_f_def
    apply (rule native_pointwise)
    subgoal for t by (cases "fst (fst t)")
      (auto simp: case_prod_unfold intro!: native_const native_bind native_at)
    done
  show ?thesis unfolding split_rec_rel'_def
    using native_Rec_unfold[OF cont] unfolding SetsFixedpoints_Operations.Rec_def .
qed

lemma split_rec_rel_eval_xnil:
  fixes p q P
  shows "hs_eval (split_rec_rel' (([],p),q)) P P (p,q)"
  apply (subst split_rec_rel_unfold)
  by (simp add: split_rec_rel_f_def highret_eval2)

lemma split_rel_eval_xnotnil:
  fixes z x p q P X
  shows "safeExec P (split_rec_rel' ((z#x,p),q)) X \<Longrightarrow>
    safeExec P (StateRelMonad.bind (split_rec_rel' ((x,q),z#p)) reversepair) X"
  by (subst (asm) split_rec_rel_unfold) (simp add: split_rec_rel_f_def)

lemma bind_2_reversepair_equiv_Id:
  "(\<lambda>p. StateRelMonad.bind (reversepair p) reversepair) = StateRelMonad.ret"
proof (rule ext)
  fix p :: "int list \<times> int list"
  show "StateRelMonad.bind (reversepair p) reversepair = StateRelMonad.ret p"
    by (cases p) (simp add: reversepair_def bind_ret_left)
qed

definition mergesortrec_f :: "(int list \<Rightarrow> int list MONAD) \<Rightarrow> int list \<Rightarrow> int list MONAD" where
  "mergesortrec_f W x = StateRelMonad.bind (split_rel x) (\<lambda>(p1,q1).
    case q1 of [] \<Rightarrow> StateRelMonad.ret p1
    | _#_ \<Rightarrow> StateRelMonad.bind (W p1) (\<lambda>p2.
      StateRelMonad.bind (W q1) (\<lambda>q2. merge_rel p2 q2)))"

definition mergesortrec where
  "mergesortrec = SetsFixedpoints_Operations.Lfix Orderings.bot (\<lambda>T. SUP n. T n) mergesortrec_f"

definition mergesortrec_loc0 :: "(int list \<times> int list) \<Rightarrow> int list MONAD" where
  "mergesortrec_loc0 = (\<lambda>(p1,q1). case q1 of [] \<Rightarrow> StateRelMonad.ret p1
    | _#_ \<Rightarrow> StateRelMonad.bind (mergesortrec p1) (\<lambda>p2.
      StateRelMonad.bind (mergesortrec q1) (\<lambda>q2. merge_rel p2 q2)))"
definition mergesortrec_loc1 where
  "mergesortrec_loc1 q1 p2 = StateRelMonad.bind (mergesortrec q1) (\<lambda>q2. merge_rel p2 q2)"
definition mergesortrec_loc2 where "mergesortrec_loc2 p2 q2 = merge_rel p2 q2"

lemma mergesortrec_unfold: "mergesortrec = mergesortrec_f mergesortrec"
proof -
  have cont: "native_cont mergesortrec_f"
    unfolding mergesortrec_f_def
    apply (rule native_pointwise)
    apply (rule native_bind[OF native_const])
    subgoal for x pq by (cases "snd pq")
      (auto simp: case_prod_unfold intro!: native_const native_bind native_at)
    done
  show ?thesis unfolding mergesortrec_def
    using native_Rec_unfold[OF cont] unfolding SetsFixedpoints_Operations.Rec_def .
qed

fun incr_aux :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "incr_aux [] x = True"
| "incr_aux (y#ys) x = (x \<le> y \<and> incr_aux ys y)"

definition incr :: "int list \<Rightarrow> bool" where
  "incr l = (case l of [] \<Rightarrow> True | x#xs \<Rightarrow> incr_aux xs x)"

definition ext_sort :: "int list \<Rightarrow> int list MONAD" where
  "ext_sort l = (\<lambda>_ l' _. mset l = mset l' \<and> incr l')"
definition ext_split :: "int list \<Rightarrow> (int list \<times> int list) MONAD" where
  "ext_split l = (\<lambda>_ (l0,l1) _. mset l = mset (l0@l1))"

definition gmergesortrec_f :: "(int list \<Rightarrow> int list MONAD) \<Rightarrow> int list \<Rightarrow> int list MONAD" where
  "gmergesortrec_f W x = choice (ext_sort x)
    (StateRelMonad.bind (test' (Zlength x \<ge> 2)) (\<lambda>_.
      StateRelMonad.bind (ext_split x) (\<lambda>(p1,q1).
        StateRelMonad.bind (W p1) (\<lambda>p2.
          StateRelMonad.bind (W q1) (\<lambda>q2. merge_rel p2 q2)))))"
definition gmergesortrec where
  "gmergesortrec = SetsFixedpoints_Operations.Lfix Orderings.bot (\<lambda>T. SUP n. T n) gmergesortrec_f"
definition gmergesortrec_loc0 :: "(int list \<times> int list) \<Rightarrow> int list MONAD" where
  "gmergesortrec_loc0 = (\<lambda>(p1,q1). StateRelMonad.bind (gmergesortrec p1) (\<lambda>p2.
    StateRelMonad.bind (gmergesortrec q1) (\<lambda>q2. merge_rel p2 q2)))"
definition gmergesortrec_loc1 where
  "gmergesortrec_loc1 q1 p2 = StateRelMonad.bind (gmergesortrec q1) (\<lambda>q2. merge_rel p2 q2)"

lemma gmergesortrec_unfold: "gmergesortrec = gmergesortrec_f gmergesortrec"
proof -
  have cont: "native_cont gmergesortrec_f"
    unfolding gmergesortrec_f_def
    apply (rule native_pointwise)
    apply (rule native_choice[OF native_const])
    apply (rule native_bind[OF native_const])
    apply (rule native_bind[OF native_const])
    subgoal for x u pq by (auto simp: case_prod_unfold intro!: native_bind native_at native_const)
    done
  show ?thesis unfolding gmergesortrec_def
    using native_Rec_unfold[OF cont] unfolding SetsFixedpoints_Operations.Rec_def .
qed

inductive permutation_source :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  nil: "permutation_source [] []"
| skip: "permutation_source xs ys \<Longrightarrow> permutation_source (x#xs) (x#ys)"
| swap: "permutation_source (y#x#xs) (x#y#xs)"
| trans: "permutation_source xs ys \<Longrightarrow> permutation_source ys zs \<Longrightarrow> permutation_source xs zs"

lemma permutation_source_refl: "permutation_source xs xs"
  by (induction xs) (auto intro: permutation_source.intros)

lemma permutation_source_move_front:
  "permutation_source (a#(xs@ys)) (xs@a#ys)"
proof (induction xs)
  case Nil show ?case by (simp add: permutation_source_refl)
next
  case (Cons x xs)
  show ?case by (simp only: append_Cons;
    rule permutation_source.trans[OF permutation_source.swap permutation_source.skip[OF Cons.IH]])
qed

lemma permutation_source_mset:
  "permutation_source xs ys \<Longrightarrow> mset xs = mset ys"
  by (induction rule: permutation_source.induct) (auto simp: ac_simps)

lemma mset_permutation_source:
  "mset xs = mset ys \<Longrightarrow> permutation_source xs ys"
proof (induction xs arbitrary: ys)
  case Nil
  then have "ys=[]" by simp
  then show ?case by (simp add: permutation_source.nil)
next
  case (Cons a xs)
  have "a \<in> set ys" using mset_eq_setD[OF Cons.prems] by auto
  then obtain us vs where shape: "ys=us@a#vs" by (meson split_list)
  have eq: "mset xs=mset (us@vs)" using Cons.prems by (simp add: shape ac_simps)
  have ih: "permutation_source xs (us@vs)" by (rule Cons.IH[OF eq])
  show ?case unfolding shape
    by (rule permutation_source.trans[OF permutation_source.skip[OF ih] permutation_source_move_front])
qed

lemma source_Permutation_iff:
  "permutation_source xs ys \<longleftrightarrow> mset xs = mset ys"
  using permutation_source_mset mset_permutation_source by blast

theorem merge_perm:
  fixes l1 l2
  shows "Hoare (\<lambda>_. True) (merge_rel l1 l2) (\<lambda>r _. mset (l1@l2) = mset r)"
proof -
  let ?P = "\<lambda>((xs,ys),zs) (_::unit). mset (l1@l2) = mset (xs@ys@zs)"
  let ?Q = "\<lambda>r (_::unit). mset (l1@l2) = mset r"
  have step: "Hoare (?P t) (merge_body t)
    (\<lambda>r s. case r of by_continue t \<Rightarrow> ?P t s | by_break ys \<Rightarrow> ?Q ys s)" for t
    by (cases "fst (fst t)"; cases "snd (fst t)")
      (auto simp: Hoare_def merge_body_def StateRelMonad.bind_def StateRelMonad.ret_def
        choice_def test'_def case_prod_unfold ac_simps)
  have invariant: "Hoare (?P ((l1,l2),[])) (repeat_break merge_body ((l1,l2),[])) ?Q"
    by (rule Hoare_repeat_break[OF step])
  show ?thesis using invariant by (simp add: merge_rel_def)
qed

lemma incr_aux_sorted: "incr_aux xs x \<longleftrightarrow> sorted (x#xs)"
  by (induction xs arbitrary: x) (simp_all only: incr_aux.simps sorted2_simps)

lemma incr_sorted: "incr xs \<longleftrightarrow> sorted xs"
  by (cases xs) (simp_all add: incr_def incr_aux_sorted)

lemma incr_app_cons:
  "incr (l1@[x]) \<Longrightarrow> incr (x#l2) \<Longrightarrow> incr (l1@x#l2)"
  by (auto simp: incr_sorted sorted_append intro: order_trans)

lemma incr_app_cons_inv1:
  "incr (l1@x#l2) \<Longrightarrow> incr (l1@[x])"
  by (auto simp: incr_sorted sorted_append)

lemma incr_app_cons_inv2:
  "incr (l1@x#l2) \<Longrightarrow> incr (x#l2)"
  by (auto simp: incr_sorted sorted_append)

lemma merge_prefix_step:
  assumes left: "incr (zs@x#xs)" and right: "incr (zs@y#ys)" and le: "x \<le> y"
  shows "incr (zs@x#y#ys)"
proof -
  have prefix: "incr (zs@[x])" by (rule incr_app_cons_inv1[OF left])
  have tail: "incr (y#ys)" by (rule incr_app_cons_inv2[OF right])
  have suffix: "incr (x#y#ys)" using tail le by (simp add: incr_def)
  show ?thesis by (rule incr_app_cons[OF prefix suffix])
qed

theorem merge_incr:
  assumes sorted1: "incr l1" and sorted2: "incr l2"
  shows "Hoare (\<lambda>_. True) (merge_rel l1 l2) (\<lambda>r _. incr r)"
proof -
  let ?P = "\<lambda>((xs,ys),zs) (_::unit). incr (zs@xs) \<and> incr (zs@ys)"
  have step: "Hoare (?P t) (merge_body t)
    (\<lambda>r s. case r of by_continue t \<Rightarrow> ?P t s | by_break ys \<Rightarrow> incr ys)" for t
    by (cases "fst (fst t)"; cases "snd (fst t)")
      (auto simp: Hoare_def merge_body_def StateRelMonad.bind_def StateRelMonad.ret_def
        choice_def test'_def case_prod_unfold intro: merge_prefix_step)
  have invariant: "Hoare (?P ((l1,l2),[])) (repeat_break merge_body ((l1,l2),[])) (\<lambda>r _. incr r)"
    by (rule Hoare_repeat_break[OF step])
  show ?thesis using invariant sorted1 sorted2 by (simp add: merge_rel_def)
qed

theorem functional_correctness_merge:
  "incr l1 \<Longrightarrow> incr l2 \<Longrightarrow>
   Hoare (\<lambda>_. True) (merge_rel l1 l2) (\<lambda>r _. mset (l1@l2) = mset r \<and> incr r)"
  by (rule Hoare_conj[OF merge_perm]; rule merge_incr; assumption)

fun split_acc :: "int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<times> int list" where
  "split_acc [] p q = (p,q)"
| "split_acc (h#xs) p q = (case split_acc xs q (h#p) of (u,v) \<Rightarrow> (v,u))"

lemma split_acc_evaluation:
  "split_rec_rel' ((xs,p),q) = StateRelMonad.ret (split_acc xs p q)"
proof (induction xs arbitrary: p q)
  case Nil
  show ?case by (subst split_rec_rel_unfold) (simp add: split_rec_rel_f_def)
next
  case (Cons h xs)
  show ?case
    apply (subst split_rec_rel_unfold)
    apply (simp only: split_rec_rel_f_def prod.case list.case)
    apply (subst Cons.IH)
    by (cases "split_acc xs q (h#p)") (simp add: bind_ret_left reversepair_def)
qed

lemma split_acc_invariant:
  "case split_acc xs p q of (u,v) \<Rightarrow>
    mset (xs@p@q) = mset (u@v) \<and>
    length p \<le> length u \<and> length q \<le> length v \<and>
    length v - length q \<le> length u - length p \<and>
    length u - length p \<le> Suc (length v - length q)"
proof (induction xs arbitrary: p q)
  case Nil show ?case by simp
next
  case (Cons h xs)
  obtain u v where pair: "split_acc xs q (h#p) = (u,v)" by (cases "split_acc xs q (h#p)") auto
  have ih: "mset (xs@q@h#p) = mset (u@v)"
    "length q \<le> length u" "Suc (length p) \<le> length v"
    "length v - Suc (length p) \<le> length u - length q"
    "length u - length q \<le> Suc (length v - Suc (length p))"
    using Cons.IH[of q "h#p"] by (auto simp: pair)
  have perm: "mset ((h#xs)@p@q) = mset (v@u)" using ih(1) by (simp add: ac_simps)
  have bounds: "length p \<le> length v \<and> length q \<le> length u \<and>
    length u - length q \<le> length v - length p \<and>
    length v - length p \<le> Suc (length u - length q)"
    using ih(2-5) by presburger
  show ?case using perm bounds by (simp add: pair)
qed

theorem functional_correctness_split:
  "Hoare (\<lambda>_. True) (split_rel l)
    (\<lambda>(l1,l2) _. mset l = mset (l1@l2) \<and> 0 \<le> length l1 - length l2 \<and> length l1 - length l2 \<le> 1)"
proof -
  obtain u v where pair: "split_acc l [] [] = (u,v)" by (cases "split_acc l [] []") auto
  have inv: "mset l=mset (u@v)" "length v \<le> length u" "length u \<le> Suc (length v)"
    using split_acc_invariant[of l "[]" "[]"] by (auto simp: pair)
  show ?thesis
    using inv by (auto simp: split_rel_def split_acc_evaluation pair Hoare_def StateRelMonad.ret_def; presburger)
qed

lemma split_rel_refine_ext_split: "split_rel l \<le> ext_split l"
  using functional_correctness_split[of l]
  by (auto simp: le_fun_def Hoare_def ext_split_def split: prod.splits)

lemma incr_short: "length xs \<le> 1 \<Longrightarrow> incr xs"
proof (cases xs)
  case Nil then show ?thesis by (simp add: incr_def)
next
  case (Cons x ys)
  assume "length xs \<le> 1"
  then have "ys=[]" by (simp add: Cons)
  with Cons show ?thesis by (simp add: incr_def)
qed

lemma recursive_merge_rule:
  assumes wp: "Hoare (\<lambda>_. True) (W p) (\<lambda>r _. mset p=mset r \<and> incr r)"
    and wq: "Hoare (\<lambda>_. True) (W q) (\<lambda>r _. mset q=mset r \<and> incr r)"
    and split: "mset l=mset (p@q)"
  shows "Hoare (\<lambda>_. True)
    (StateRelMonad.bind (W p) (\<lambda>p2. StateRelMonad.bind (W q) (\<lambda>q2. merge_rel p2 q2)))
    (\<lambda>r _. mset l=mset r \<and> incr r)"
proof (rule Hoare_bind[OF wp])
  fix p2
  show "Hoare (\<lambda>_. mset p=mset p2 \<and> incr p2)
    (StateRelMonad.bind (W q) (\<lambda>q2. merge_rel p2 q2)) (\<lambda>r _. mset l=mset r \<and> incr r)"
  proof (rule Hoare_stateless)
    assume p: "mset p=mset p2 \<and> incr p2"
    show "Hoare (\<lambda>_. True) (StateRelMonad.bind (W q) (\<lambda>q2. merge_rel p2 q2)) (\<lambda>r _. mset l=mset r \<and> incr r)"
    proof (rule Hoare_bind[OF wq])
      fix q2
      show "Hoare (\<lambda>_. mset q=mset q2 \<and> incr q2) (merge_rel p2 q2) (\<lambda>r _. mset l=mset r \<and> incr r)"
      proof (rule Hoare_stateless)
        assume q: "mset q=mset q2 \<and> incr q2"
        have merge: "Hoare (\<lambda>_. True) (merge_rel p2 q2) (\<lambda>r _. mset (p2@q2)=mset r \<and> incr r)"
          by (rule functional_correctness_merge) (use p q in auto)
        show "Hoare (\<lambda>_. True) (merge_rel p2 q2) (\<lambda>r _. mset l=mset r \<and> incr r)"
          using merge p q split by (simp add: mset_append)
      qed
    qed
  qed
qed

theorem functional_correctness_mergesort:
  "Hoare ATrue (mergesortrec l) (\<lambda>r _. mset l=mset r \<and> incr r)"
  unfolding mergesortrec_def ATrue_def
proof (rule Hoare_fix[where P="\<lambda>_ _. True" and Q="\<lambda>l r _. mset l=mset r \<and> incr r", unfolded SetsFixedpoints_Operations.Rec_def])
  fix W :: "int list \<Rightarrow> int list MONAD" and l
  assume IH: "\<And>l. Hoare (\<lambda>_. True) (W l) (\<lambda>r _. mset l=mset r \<and> incr r)"
  show "Hoare (\<lambda>_. True) (mergesortrec_f W l) (\<lambda>r _. mset l=mset r \<and> incr r)"
    unfolding mergesortrec_f_def
  proof (rule Hoare_bind[OF functional_correctness_split])
    fix pq :: "int list \<times> int list"
    obtain p q where shape: "pq=(p,q)" by (cases pq) auto
    show "Hoare ((\<lambda>(p,q) _. mset l=mset (p@q) \<and> 0 \<le> length p-length q \<and> length p-length q \<le> 1) pq)
      ((\<lambda>(p,q). case q of [] \<Rightarrow> StateRelMonad.ret p | _#_ \<Rightarrow>
        StateRelMonad.bind (W p) (\<lambda>p2. StateRelMonad.bind (W q) (\<lambda>q2. merge_rel p2 q2))) pq)
      (\<lambda>r _. mset l=mset r \<and> incr r)"
      unfolding shape split_conv
    proof (rule Hoare_stateless)
      assume split: "mset l=mset (p@q) \<and> 0 \<le> length p-length q \<and> length p-length q \<le> 1"
      show "Hoare (\<lambda>_. True)
        (case q of [] \<Rightarrow> StateRelMonad.ret p | _#_ \<Rightarrow>
          StateRelMonad.bind (W p) (\<lambda>p2. StateRelMonad.bind (W q) (\<lambda>q2. merge_rel p2 q2)))
        (\<lambda>r _. mset l=mset r \<and> incr r)"
      proof (cases q)
        case Nil
        have "incr p" using split by (auto simp: Nil intro: incr_short)
        with split show ?thesis by (simp add: Nil Hoare_def StateRelMonad.ret_def)
      next
        case (Cons h qs)
        show ?thesis unfolding Cons list.case
          by (rule recursive_merge_rule[OF IH IH]) (use split in \<open>auto simp: Cons\<close>)
      qed
    qed
  qed
qed

lemma ext_sort_fact:
  "Hoare ATrue (ext_sort l) (\<lambda>r _. mset l=mset r \<and> incr r)"
  by (auto simp: Hoare_def ext_sort_def)

lemma ext_split_fact:
  "Hoare ATrue (ext_split l) (\<lambda>(p,q) _. mset l=mset (p@q))"
  by (auto simp: Hoare_def ext_split_def split: prod.splits)

theorem functional_correctness_gmergesort:
  "Hoare ATrue (gmergesortrec l) (\<lambda>r _. mset l=mset r \<and> incr r)"
  unfolding gmergesortrec_def ATrue_def
proof (rule Hoare_fix[where P="\<lambda>_ _. True" and Q="\<lambda>l r _. mset l=mset r \<and> incr r", unfolded SetsFixedpoints_Operations.Rec_def])
  fix W :: "int list \<Rightarrow> int list MONAD" and l
  assume IH: "\<And>l. Hoare (\<lambda>_. True) (W l) (\<lambda>r _. mset l=mset r \<and> incr r)"
  show "Hoare (\<lambda>_. True) (gmergesortrec_f W l) (\<lambda>r _. mset l=mset r \<and> incr r)"
    unfolding gmergesortrec_f_def
    apply (rule Hoare_choice)
     apply (rule ext_sort_fact[unfolded ATrue_def])
    apply (rule Hoare_assume_bind')
    apply (rule Hoare_bind[OF ext_split_fact[unfolded ATrue_def]])
    subgoal for pq
      apply (cases pq; rename_tac p q)
      apply (simp only: split_conv)
      apply (rule Hoare_stateless)
      apply (rule recursive_merge_rule[OF IH IH])
      by assumption
    done
qed

end
