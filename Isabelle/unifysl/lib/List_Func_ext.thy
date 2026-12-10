theory List_Func_ext
  imports "./Equivalence_ext" "HOL-Library.Multiset"
begin

unbundle proper_relation_syntax


(*
  Rocq: Rocq/unifysl/lib/List_Func_ext.v
  Rocq SHA-256: A835D153879E9BB282E7CAD6A50C9206C20117F82206AE2B297E9C7F6A69525C
  Lean: Lean/unifysl/Unifysl/Lib/List_Func_ext.lean
  Lean SHA-256: 9175914636BB6E2B0B9B2E2227F1C1C7BD875F49F221D9ECB952703225E2068A

  Rocq Proper instances are explicit properness theorems in HOL.  This keeps
  the source relations as parameters and avoids selecting one global relation
  for a carrier type.
*)

inductive Permutation :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  perm_nil: "Permutation [] []"
| perm_skip: "Permutation l l' \<Longrightarrow> Permutation (x # l) (x # l')"
| perm_swap: "Permutation (y # x # l) (x # y # l)"
| perm_trans: "Permutation l l' \<Longrightarrow> Permutation l' l'' \<Longrightarrow> Permutation l l''"

lemma Permutation_length:
  "Permutation l l' \<Longrightarrow> length l = length l'"
  by (induction rule: Permutation.induct) auto

lemma Permutation_mset:
  "Permutation xs ys \<Longrightarrow> mset xs = mset ys"
  by (induction rule: Permutation.induct) (simp_all add: add_mset_commute)

lemma Permutation_refl [simp]: "Permutation xs xs"
  by (induction xs) (auto intro: Permutation.intros)

lemma Permutation_move_front:
  "Permutation (x # pre @ post) (pre @ x # post)"
proof (induction pre)
  case Nil
  then show ?case by simp
next
  case (Cons y pre)
  have swap: "Permutation (x # y # pre @ post) (y # x # pre @ post)"
    by (rule Permutation.perm_swap)
  have tail: "Permutation (y # x # pre @ post) (y # pre @ x # post)"
    by (rule Permutation.perm_skip[OF Cons.IH])
  from Permutation.perm_trans[OF swap tail] show ?case by simp
qed

lemma mset_Permutation:
  "mset xs = mset ys \<Longrightarrow> Permutation xs ys"
proof (induction xs arbitrary: ys)
  case Nil
  then have "ys = []" by simp
  then show ?case by simp
next
  case (Cons x xs)
  have set_eq: "set_mset (mset (x # xs)) = set_mset (mset ys)"
    by (rule arg_cong[OF Cons.prems])
  from set_eq have set_eq': "set (x # xs) = set ys" by simp
  have "x \<in> set ys" by (subst set_eq'[symmetric], simp)
  then obtain pre post where ys: "ys = pre @ x # post"
    by (metis split_list)
  from Cons.prems have tail_mset: "mset xs = mset (pre @ post)"
    unfolding ys by simp
  have tail: "Permutation xs (pre @ post)"
    by (rule Cons.IH[OF tail_mset])
  have first: "Permutation (x # xs) (x # pre @ post)"
    by (rule Permutation.perm_skip[OF tail])
  have second: "Permutation (x # pre @ post) (pre @ x # post)"
    by (rule Permutation_move_front)
  show ?case unfolding ys by (rule Permutation.perm_trans[OF first second])
qed

lemma Permutation_iff_mset_eq:
  "Permutation xs ys \<longleftrightarrow> mset xs = mset ys"
  by (blast intro: Permutation_mset mset_Permutation)

lemma isabelle_equiv_refl:
  "Equivalence R \<Longrightarrow> R x x"
  unfolding Equivalence_def Reflexive_def by auto

lemma isabelle_equiv_sym:
  "Equivalence R \<Longrightarrow> R x y \<Longrightarrow> R y x"
  unfolding Equivalence_def Symmetric_def by auto

lemma isabelle_equiv_trans:
  "Equivalence R \<Longrightarrow> R x y \<Longrightarrow> R y z \<Longrightarrow> R x z"
  unfolding Equivalence_def Transitive_def by auto

lemma isabelle_list_all2_refl:
  "Equivalence R \<Longrightarrow> list_all2 R l l"
  using list_Reflexive unfolding Reflexive_def by auto

lemma proper_fold_left:
  fixes RA :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and RB :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'b \<Rightarrow> 'a"
  assumes proper_f: "Proper (RA \<Rightarrow>\<^sub>r (RB \<Rightarrow>\<^sub>r RA)) f"
  shows "Proper ((list_all2 RB) \<Rightarrow>\<^sub>r (RA \<Rightarrow>\<^sub>r RA)) (\<lambda>xs e. foldl f e xs)"
proof -
  have proper_f: "\<And>x1 x2 y1 y2. RA x1 x2 \<Longrightarrow> RB y1 y2 \<Longrightarrow>
      RA (f x1 y1) (f x2 y2)"
    using assms unfolding Proper_def respectful_def by blast
  have pointwise: "RA (foldl f e1 l1) (foldl f e2 l2)"
    if lists: "list_all2 RB l1 l2"
    and acc: "RA e1 e2" for l1 l2 e1 e2
  using lists acc
  proof (induction arbitrary: e1 e2)
    case Nil
    then show ?case by simp
  next
    case (Cons x xs y ys)
    from proper_f[OF Cons.prems Cons.hyps(1)] show ?case
      by (simp add: Cons.IH)
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


lemma monoid_fold_left_tail:
  fixes RA :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'b \<Rightarrow> 'a"
  assumes eq: "Equivalence RA"
  shows "RA (foldl f e (l @ [a])) (f (foldl f e l) a)"
  by (simp add: isabelle_equiv_refl[OF eq])

lemma isabelle_foldl_assoc_acc:
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eq: "Equivalence R"
    and proper_f: "\<And>x1 x2 y1 y2. R x1 x2 \<Longrightarrow> R y1 y2 \<Longrightarrow>
      R (f x1 y1) (f x2 y2)"
    and assoc: "\<And>x y z. R (f (f x y) z) (f x (f y z))"
  shows "R (foldl f (f x y) l) (f x (foldl f y l))"
  using assms
proof (induction l arbitrary: x y)
  case Nil
  then show ?case by (simp add: isabelle_equiv_refl)
next
  case (Cons z zs)
  have step:
    "R (foldl f (f (f x y) z) zs) (foldl f (f x (f y z)) zs)"
    apply (rule proper_fold_left[proper_rule_full, where RB=R])
      apply (rule Cons.prems(2); assumption)
     apply (rule isabelle_list_all2_refl[OF Cons.prems(1)])
    apply (rule Cons.prems(3))
    done
  have tail: "R (foldl f (f x (f y z)) zs) (f x (foldl f (f y z) zs))"
    by (rule Cons.IH[OF Cons.prems])
  show ?case
    using isabelle_equiv_trans[OF Cons.prems(1) step tail] by simp
qed

lemma isabelle_foldl_monoid_acc:
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eq: "Equivalence R"
    and proper_f: "\<And>x1 x2 y1 y2. R x1 x2 \<Longrightarrow> R y1 y2 \<Longrightarrow>
      R (f x1 y1) (f x2 y2)"
    and right_id: "\<And>x. R (f x e) x"
    and assoc: "\<And>x y z. R (f (f x y) z) (f x (f y z))"
  shows "R (foldl f x l) (f x (foldl f e l))"
proof -
  have start: "R x (f x e)" by (rule isabelle_equiv_sym[OF eq right_id])
  have fold_same: "\<And>x y. R x y \<Longrightarrow> R (foldl f x l) (foldl f y l)"
  proof (induction l)
    case Nil
    then show ?case by simp
  next
    case (Cons a l)
    fix x y
    assume xy: "R x y"
    have step: "R (f x a) (f y a)"
      by (rule proper_f[OF xy isabelle_equiv_refl[OF eq]])
    from Cons.IH[OF step]
    show "R (foldl f x (a # l)) (foldl f y (a # l))"
      by (simp only: foldl_Cons)
  qed
  have folded: "R (foldl f x l) (foldl f (f x e) l)"
    using fold_same[of x "f x e", OF start] .
  have associated: "R (foldl f (f x e) l) (f x (foldl f e l))"
    by (rule isabelle_foldl_assoc_acc[where R=R and f=f, OF eq proper_f assoc])
  show ?thesis by (rule isabelle_equiv_trans[OF eq folded associated])
qed

context
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and e :: 'a
  assumes eq: "Equivalence R"
    and proper_f: "Proper (R \<Rightarrow>\<^sub>r (R \<Rightarrow>\<^sub>r R)) f"
    and left_id: "\<And>x. R (f e x) x"
    and right_id: "\<And>x. R (f x e) x"
    and assoc: "\<And>x y z. R (f (f x y) z) (f x (f y z))"
begin

lemma monoid_fold_left_head:
  shows "R (foldl f e (a # l)) (f a (foldl f e l))"
proof -
  note proper_f = proper_f[proper_rule_full]
  show ?thesis
  proof -
    have same: "list_all2 R l l" by (rule isabelle_list_all2_refl[OF eq])
    have initial: "R (f e a) a" by (rule left_id)
    have head: "R (foldl f (f e a) l) (foldl f a l)"
      by (rule proper_fold_left[proper_rule_full, where RA=R and RB=R and f=f,
            OF proper_f same initial])
    have tail: "R (foldl f a l) (f a (foldl f e l))"
      by (rule isabelle_foldl_monoid_acc[where R=R and f=f,
            OF eq proper_f right_id assoc])
    from isabelle_equiv_trans[OF eq head tail]
    show ?thesis by (simp only: foldl_Cons)
  qed
qed


lemma monoid_fold_symm:
  shows "R (foldl f e l) (foldr f l e)"
proof -
  note proper_f = proper_f[proper_rule_full]
  show ?thesis
  proof (induction l)
    case Nil
    then show ?case by (simp add: isabelle_equiv_refl[OF eq])
  next
    case (Cons a l)
    have head: "R (foldl f e (a # l)) (f a (foldl f e l))"
      by (rule monoid_fold_left_head)
    have tail: "R (f a (foldl f e l)) (f a (foldr f l e))"
      by (rule proper_f[OF isabelle_equiv_refl[OF eq] Cons.IH])
    from isabelle_equiv_trans[OF eq head tail]
    show ?case by (simp only: foldr_Cons comp_apply)
  qed
qed


end

context
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and e :: 'a
  assumes eq: "Equivalence R"
    and proper_f: "Proper (R \<Rightarrow>\<^sub>r (R \<Rightarrow>\<^sub>r R)) f"
    and right_id: "\<And>x. R (f x e) x"
    and assoc: "\<And>x y z. R (f (f x y) z) (f x (f y z))"
begin

lemma monoid_fold_left_app:
  shows "R (foldl f e (l @ l')) (f (foldl f e l) (foldl f e l'))"
proof -
  note proper_f = proper_f[proper_rule_full]
  show ?thesis
  proof -
    have h: "R (foldl f (foldl f e l) l')
      (f (foldl f e l) (foldl f e l'))"
      by (rule isabelle_foldl_monoid_acc[where R=R and f=f,
            OF eq proper_f right_id assoc])
    from h show ?thesis by (simp only: foldl_append)
  qed
qed


end

lemmas proper_fold_left' = proper_fold_left

lemma proper_permutation_fold_left:
  fixes RA :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'b \<Rightarrow> 'a"
  assumes eq: "Equivalence RA"
    and proper_f: "Proper (RA \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r RA)) f"
    and swap: "\<And>x1 x2 y z. RA x1 x2 \<Longrightarrow>
      RA (f (f x1 y) z) (f (f x2 z) y)"
  shows "Proper (Permutation \<Rightarrow>\<^sub>r (RA \<Rightarrow>\<^sub>r RA)) (\<lambda>xs e. foldl f e xs)"
proof -
  have proper_f: "\<And>x1 x2 y. RA x1 x2 \<Longrightarrow> RA (f x1 y) (f x2 y)"
    using assms unfolding Proper_def respectful_def by blast
  have pointwise: "RA (foldl f e l) (foldl f e' l')"
    if perm: "Permutation l l'"
    and acc: "RA e e'" for l l' e e'
  using perm acc
  proof (induction arbitrary: e e')
    case perm_nil
    then show ?case by simp
  next
    case (perm_skip l l' x)
    from proper_f[OF perm_skip.prems] show ?case
      by (simp add: perm_skip.IH)
  next
    case (perm_swap y x l)
    have start: "RA (f (f e y) x) (f (f e' x) y)"
      by (rule swap[OF perm_swap.prems])
    have fold_same: "\<And>u v. RA u v \<Longrightarrow> RA (foldl f u l) (foldl f v l)"
    proof (induction l)
      case Nil
      then show ?case by simp
    next
      case (Cons a l)
      fix u v
      assume uv: "RA u v"
      from Cons.IH[OF proper_f[OF uv]]
      show "RA (foldl f u (a # l)) (foldl f v (a # l))"
        by (simp only: foldl_Cons)
    qed
    from fold_same[of "f (f e y) x" "f (f e' x) y", OF start]
    show ?case by (simp only: foldl_Cons)
  next
    case (perm_trans l l' l'')
    have first: "RA (foldl f e l) (foldl f e' l')"
      by (rule perm_trans.IH(1)[OF perm_trans.prems])
    have second: "RA (foldl f e' l') (foldl f e' l'')"
      by (rule perm_trans.IH(2)[OF isabelle_equiv_refl[OF eq]])
    show ?case by (rule isabelle_equiv_trans[OF eq first second])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


definition not_nil :: "'a list \<Rightarrow> bool" where
  "not_nil l \<longleftrightarrow> l \<noteq> []"

lemma not_nil_app_l: "not_nil l \<Longrightarrow> not_nil (l @ l')"
  unfolding not_nil_def by auto

datatype (plugins del: "quickcheck") sumbool = left | right

definition eq_nil_dec :: "'a list \<Rightarrow> sumbool" where
  "eq_nil_dec l = (if l = [] then left else right)"

lemma eq_nil_dec_spec:
  "eq_nil_dec l = left \<longleftrightarrow> l = []"
  "eq_nil_dec l = right \<longleftrightarrow> not_nil l"
  unfolding eq_nil_dec_def not_nil_def by auto

lemma Proper_perm_not_nil:
  "Proper (Permutation \<Rightarrow>\<^sub>r (\<longleftrightarrow>)) not_nil"
  unfolding Proper_def respectful_def not_nil_def Permutation_iff_mset_eq by auto


fun semi_group_fold :: "'a \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> 'a list \<Rightarrow> 'a" where
  "semi_group_fold dflt f [] = dflt"
| "semi_group_fold dflt f (a # l) = foldl f a l"

lemma proper_semi_group_fold:
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eq: "Equivalence R"
    and proper_f: "Proper (R \<Rightarrow>\<^sub>r (R \<Rightarrow>\<^sub>r R)) f"
  shows "Proper ((list_all2 R) \<Rightarrow>\<^sub>r R) (semi_group_fold dflt f)"
proof -
  have proper_f: "\<And>x1 x2 y1 y2. R x1 x2 \<Longrightarrow> R y1 y2 \<Longrightarrow>
      R (f x1 y1) (f x2 y2)"
    using assms unfolding Proper_def respectful_def by blast
  have pointwise: "R (semi_group_fold dflt f l) (semi_group_fold dflt f l')"
    if lists: "list_all2 R l l'" for l l'
  using lists
  proof cases
    case Nil
    then show ?thesis by (simp add: isabelle_equiv_refl[OF eq])
  next
    case (Cons x xs y ys)
    have h: "R (foldl f x xs) (foldl f y ys)"
      by (rule proper_fold_left[proper_rule_full, where RA=R and RB=R and f=f,
            OF proper_f Cons(4) Cons(3)])
    from h Cons show ?thesis by simp
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


lemma semi_group_fold_app:
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eq: "Equivalence R"
    and proper_f: "Proper (R \<Rightarrow>\<^sub>r (R \<Rightarrow>\<^sub>r R)) f"
    and assoc: "\<And>x y z. R (f (f x y) z) (f x (f y z))"
    and nl: "not_nil l" and nr: "not_nil l'"
  shows "R (semi_group_fold dflt f (l @ l'))
    (f (semi_group_fold dflt f l) (semi_group_fold dflt f l'))"
proof -
  note proper_f = proper_f[proper_rule_full]
  show ?thesis
  proof (cases l)
    case Nil
    then show ?thesis using nl unfolding not_nil_def by simp
  next
    case (Cons a xs)
    note l_eq = Cons
    show ?thesis
    proof (cases l')
      case Nil
      then show ?thesis using nr unfolding not_nil_def by simp
    next
      case (Cons b ys)
      have h: "R (foldl f (f (foldl f a xs) b) ys)
        (f (foldl f a xs) (foldl f b ys))"
        by (rule isabelle_foldl_assoc_acc[where R=R and f=f,
              OF eq proper_f assoc])
      from h show ?thesis
        unfolding l_eq Cons by (simp only: append_Cons foldl_append semi_group_fold.simps foldl_Cons)
    qed
  qed
qed


lemma isabelle_semi_group_fold_cons:
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eq: "Equivalence R"
    and proper_f: "\<And>x1 x2 y1 y2. R x1 x2 \<Longrightarrow> R y1 y2 \<Longrightarrow>
      R (f x1 y1) (f x2 y2)"
    and assoc: "\<And>x y z. R (f (f x y) z) (f x (f y z))"
    and ntail: "not_nil tail"
  shows "R (f a (semi_group_fold dflt f tail))
    (semi_group_fold dflt f (a # tail))"
proof -
  have nsingle: "not_nil [a]" by (simp add: not_nil_def)
  have forward: "R (semi_group_fold dflt f ([a] @ tail))
    (f (semi_group_fold dflt f [a]) (semi_group_fold dflt f tail))"
    apply (rule semi_group_fold_app[proper_rule_full, where R=R and f=f and dflt=dflt])
        apply (rule eq)
       apply (rule proper_f; assumption)
      apply (rule assoc)
     apply (rule nsingle)
    apply (rule ntail)
    done
  from isabelle_equiv_sym[OF eq forward]
  show ?thesis
    by (simp only: semi_group_fold.simps append_Cons append_Nil foldl_Nil)
qed

lemma isabelle_semi_group_fold_app_rev:
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eq: "Equivalence R"
    and proper_f: "\<And>x1 x2 y1 y2. R x1 x2 \<Longrightarrow> R y1 y2 \<Longrightarrow>
      R (f x1 y1) (f x2 y2)"
    and assoc: "\<And>x y z. R (f (f x y) z) (f x (f y z))"
    and nl: "not_nil l" and nr: "not_nil r"
  shows "R (f (semi_group_fold dflt f l) (semi_group_fold dflt f r))
    (semi_group_fold dflt f (l @ r))"
proof -
  have forward: "R (semi_group_fold dflt f (l @ r))
    (f (semi_group_fold dflt f l) (semi_group_fold dflt f r))"
    apply (rule semi_group_fold_app[proper_rule_full, where R=R and f=f and dflt=dflt])
        apply (rule eq)
       apply (rule proper_f; assumption)
      apply (rule assoc)
     apply (rule nl)
    apply (rule nr)
    done
  show ?thesis by (rule isabelle_equiv_sym[OF eq forward])
qed

lemma isabelle_semi_group_fold_concat_step:
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eq: "Equivalence R"
    and proper_f: "\<And>x1 x2 y1 y2. R x1 x2 \<Longrightarrow> R y1 y2 \<Longrightarrow>
      R (f x1 y1) (f x2 y2)"
    and assoc: "\<And>x y z. R (f (f x y) z) (f x (f y z))"
    and nl: "not_nil l"
    and ntail: "not_nil tail"
    and nmapped: "not_nil mapped"
    and ih: "R (semi_group_fold dflt f tail) (semi_group_fold dflt f mapped)"
  shows "R (semi_group_fold dflt f (l @ tail))
    (semi_group_fold dflt f (semi_group_fold dflt f l # mapped))"
proof -
  have h1: "R (semi_group_fold dflt f (l @ tail))
    (f (semi_group_fold dflt f l) (semi_group_fold dflt f tail))"
    apply (rule semi_group_fold_app[proper_rule_full, where R=R and f=f and dflt=dflt])
        apply (rule eq)
       apply (rule proper_f; assumption)
      apply (rule assoc)
     apply (rule nl)
    apply (rule ntail)
    done
  have h2: "R (f (semi_group_fold dflt f l) (semi_group_fold dflt f tail))
    (f (semi_group_fold dflt f l) (semi_group_fold dflt f mapped))"
    by (rule proper_f[OF isabelle_equiv_refl[OF eq] ih])
  have h3: "R (f (semi_group_fold dflt f l) (semi_group_fold dflt f mapped))
    (semi_group_fold dflt f (semi_group_fold dflt f l # mapped))"
    apply (rule isabelle_semi_group_fold_cons[where R=R and f=f and dflt=dflt])
       apply (rule eq)
      apply (rule proper_f; assumption)
     apply (rule assoc)
    apply (rule nmapped)
    done
  have h12: "R (semi_group_fold dflt f (l @ tail))
    (f (semi_group_fold dflt f l) (semi_group_fold dflt f mapped))"
    by (rule isabelle_equiv_trans[OF eq h1 h2])
  show ?thesis by (rule isabelle_equiv_trans[OF eq h12 h3])
qed

lemma semi_group_fold_concat:
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eq: "Equivalence R"
    and proper_f: "Proper (R \<Rightarrow>\<^sub>r (R \<Rightarrow>\<^sub>r R)) f"
    and assoc: "\<And>x y z. R (f (f x y) z) (f x (f y z))"
    and nonempty: "list_all (not_nil) ls"
  shows "R (semi_group_fold dflt f (concat ls))
    (semi_group_fold dflt f (map (semi_group_fold dflt f) ls))"
proof -
  note proper_f = proper_f[proper_rule_full]
  show ?thesis
  using nonempty
  proof (induction ls)
    case Nil
    then show ?case by (simp add: isabelle_equiv_refl[OF eq])
  next
    case (Cons l ls)
    have nl: "not_nil l" using Cons.prems by simp
    have nls: "list_all not_nil ls" using Cons.prems by simp
    have ih0: "R (semi_group_fold dflt f (concat ls))
      (semi_group_fold dflt f (map (semi_group_fold dflt f) ls))"
      by (rule Cons.IH[OF nls])
    show ?case
    proof (cases ls)
      case Nil
      then show ?thesis by (simp add: isabelle_equiv_refl[OF eq])
    next
      case (Cons l' rest)
      have nl': "not_nil l'" using nls Cons by simp
      have ntail: "not_nil (concat (l' # rest))"
        using not_nil_app_l[OF nl', of "concat rest"] by simp
      have nmap: "not_nil (map (semi_group_fold dflt f) (l' # rest))"
        unfolding not_nil_def by simp
      have ih: "R (semi_group_fold dflt f (concat (l' # rest)))
        (semi_group_fold dflt f (map (semi_group_fold dflt f) (l' # rest)))"
        using ih0 Cons by simp
      have step: "R (semi_group_fold dflt f (l @ concat (l' # rest)))
        (semi_group_fold dflt f
          (semi_group_fold dflt f l # map (semi_group_fold dflt f) (l' # rest)))"
        apply (rule isabelle_semi_group_fold_concat_step[where R=R and f=f and dflt=dflt])
              apply (rule eq)
             apply (rule proper_f; assumption)
            apply (rule assoc)
           apply (rule nl)
          apply (rule ntail)
         apply (rule nmap)
        apply (rule ih)
        done
      from step show ?thesis
        unfolding Cons by simp
    qed
  qed
qed


lemma comm_semi_group_fold_perm:
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes eq: "Equivalence R"
    and proper_f: "Proper (R \<Rightarrow>\<^sub>r (R \<Rightarrow>\<^sub>r R)) f"
    and comm: "\<And>x y. R (f x y) (f y x)"
    and assoc: "\<And>x y z. R (f (f x y) z) (f x (f y z))"
    and perm: "Permutation l l'"
  shows "R (semi_group_fold dflt f l) (semi_group_fold dflt f l')"
proof -
  note proper_f = proper_f[proper_rule_full]
  show ?thesis
  using perm
  proof induction
    case perm_nil
    then show ?case by (simp add: isabelle_equiv_refl[OF eq])
  next
    case (perm_skip l l' x)
    show ?case
    proof (cases l)
      case Nil
      have l'_nil: "l' = []"
        using Permutation_length[OF perm_skip.hyps] Nil
        by (cases l') auto
      show ?thesis unfolding Nil l'_nil
        by (simp add: isabelle_equiv_refl[OF eq])
    next
      case (Cons a xs)
      obtain b ys where l'_eq: "l' = b # ys"
        using Permutation_length[OF perm_skip.hyps] Cons
        by (cases l') auto
      have ih: "R (semi_group_fold dflt f (a # xs))
        (semi_group_fold dflt f (b # ys))"
        using perm_skip.IH unfolding Cons l'_eq .
      have h1: "R (semi_group_fold dflt f (x # a # xs))
        (f x (semi_group_fold dflt f (a # xs)))"
      proof -
        have "R (semi_group_fold dflt f ([x] @ (a # xs)))
          (f (semi_group_fold dflt f [x]) (semi_group_fold dflt f (a # xs)))"
          apply (rule semi_group_fold_app[proper_rule_full, where R=R and f=f and dflt=dflt])
              apply (rule eq)
             apply (rule proper_f; assumption)
            apply (rule assoc)
           apply (simp add: not_nil_def)
          apply (simp add: not_nil_def)
          done
        then show ?thesis by simp
      qed
      have h2: "R (f x (semi_group_fold dflt f (a # xs)))
        (f x (semi_group_fold dflt f (b # ys)))"
        by (rule proper_f[OF isabelle_equiv_refl[OF eq] ih])
      have h3: "R (f x (semi_group_fold dflt f (b # ys)))
        (semi_group_fold dflt f (x # b # ys))"
      proof -
        have "R (f (semi_group_fold dflt f [x]) (semi_group_fold dflt f (b # ys)))
          (semi_group_fold dflt f ([x] @ (b # ys)))"
          apply (rule isabelle_semi_group_fold_app_rev[where R=R and f=f and dflt=dflt])
              apply (rule eq)
             apply (rule proper_f; assumption)
            apply (rule assoc)
           apply (simp add: not_nil_def)
          apply (simp add: not_nil_def)
          done
        then show ?thesis by simp
      qed
      show ?thesis unfolding Cons l'_eq
        by (rule isabelle_equiv_trans[OF eq h1 isabelle_equiv_trans[OF eq h2 h3]])
    qed
  next
    case (perm_swap y x l)
    show ?case
    proof (cases l)
      case Nil
      then show ?thesis by (simp add: comm)
    next
      case (Cons z zs)
      have h1: "R (semi_group_fold dflt f (y # x # z # zs))
        (f (semi_group_fold dflt f [y,x]) (semi_group_fold dflt f (z # zs)))"
      proof -
        have "R (semi_group_fold dflt f ([y,x] @ (z # zs)))
          (f (semi_group_fold dflt f [y,x]) (semi_group_fold dflt f (z # zs)))"
          apply (rule semi_group_fold_app[proper_rule_full, where R=R and f=f and dflt=dflt])
              apply (rule eq)
             apply (rule proper_f; assumption)
            apply (rule assoc)
           apply (simp add: not_nil_def)
          apply (simp add: not_nil_def)
          done
        then show ?thesis by simp
      qed
      have base: "R (semi_group_fold dflt f [y,x]) (semi_group_fold dflt f [x,y])"
        by (simp add: comm)
      have h2: "R (f (semi_group_fold dflt f [y,x]) (semi_group_fold dflt f (z # zs)))
        (f (semi_group_fold dflt f [x,y]) (semi_group_fold dflt f (z # zs)))"
        by (rule proper_f[OF base isabelle_equiv_refl[OF eq]])
      have h3: "R (f (semi_group_fold dflt f [x,y]) (semi_group_fold dflt f (z # zs)))
        (semi_group_fold dflt f (x # y # z # zs))"
      proof -
        have "R (f (semi_group_fold dflt f [x,y]) (semi_group_fold dflt f (z # zs)))
          (semi_group_fold dflt f ([x,y] @ (z # zs)))"
          apply (rule isabelle_semi_group_fold_app_rev[where R=R and f=f and dflt=dflt])
              apply (rule eq)
             apply (rule proper_f; assumption)
            apply (rule assoc)
           apply (simp add: not_nil_def)
          apply (simp add: not_nil_def)
          done
        then show ?thesis by simp
      qed
      show ?thesis unfolding Cons
        by (rule isabelle_equiv_trans[OF eq h1 isabelle_equiv_trans[OF eq h2 h3]])
    qed
  next
    case (perm_trans l l' l'')
    have first: "R (semi_group_fold dflt f l) (semi_group_fold dflt f l')"
      by (rule perm_trans.IH(1))
    have second: "R (semi_group_fold dflt f l') (semi_group_fold dflt f l'')"
      by (rule perm_trans.IH(2))
    show ?case by (rule isabelle_equiv_trans[OF eq first second])
  qed
qed


lemma Forall2_impl:
  assumes pq: "\<And>a b. P a b \<Longrightarrow> Q a b"
    and lists: "list_all2 P lA lB"
  shows "list_all2 Q lA lB"
  using lists by induction (auto intro: pq)

lemma Forall2_rev:
  "list_all2 (\<lambda>b a. P a b) lB lA \<Longrightarrow> list_all2 P lA lB"
  by (induction rule: list_all2_induct) auto

unbundle no proper_relation_syntax

end
