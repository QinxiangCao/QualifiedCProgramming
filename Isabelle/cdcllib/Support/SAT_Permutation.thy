theory SAT_Permutation
  imports "HOL-Library.Multiset"
begin

text \<open>The four rules of Rocq's list permutation, with a multiset bridge.
  This relation only certifies the standard representation used in public statements.\<close>

inductive rocq_permutation :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  nil: "rocq_permutation [] []"
| skip: "rocq_permutation xs ys \<Longrightarrow> rocq_permutation (x # xs) (x # ys)"
| swap: "rocq_permutation (y # x # xs) (x # y # xs)"
| trans: "rocq_permutation xs ys \<Longrightarrow> rocq_permutation ys zs \<Longrightarrow> rocq_permutation xs zs"

lemma permutation_refl: "rocq_permutation xs xs"
  by (induction xs) (auto intro: rocq_permutation.intros)

lemma permutation_middle: "rocq_permutation (a # xs @ ys) (xs @ a # ys)"
proof (induction xs)
  case Nil
  then show ?case by (simp add: permutation_refl)
next
  case (Cons x xs)
  have first: "rocq_permutation (a # x # xs @ ys) (x # a # xs @ ys)"
    by (rule rocq_permutation.swap)
  have second: "rocq_permutation (x # a # xs @ ys) (x # xs @ a # ys)"
    by (rule rocq_permutation.skip[OF Cons.IH])
  show ?case using rocq_permutation.trans[OF first second] by simp
qed

lemma rocq_permutation_iff_mset:
  "rocq_permutation xs ys \<longleftrightarrow> mset xs = mset ys"
proof
  assume "rocq_permutation xs ys"
  then show "mset xs = mset ys" by induction auto
next
  assume "mset xs = mset ys"
  then show "rocq_permutation xs ys"
  proof (induction xs arbitrary: ys)
    case Nil
    then show ?case by (simp add: rocq_permutation.nil)
  next
    case (Cons x xs)
    have "x \<in> set ys" using Cons.prems by (metis mset_eq_setD set_ConsD list.set_intros(1))
    then obtain us vs where ys: "ys = us @ x # vs" by (meson split_list)
    have eq: "mset xs = mset (us @ vs)" using Cons.prems ys by simp
    have "rocq_permutation (x # xs) (x # us @ vs)"
      by (rule rocq_permutation.skip[OF Cons.IH[OF eq]])
    then show ?case using permutation_middle[of x us vs] ys
      by (auto intro: rocq_permutation.trans)
  qed
qed

end
