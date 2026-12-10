theory Trace_Adjacency
  imports Main
begin

lemma adjacent_append:
  assumes ne: "xs\<noteq>[]" and last: "last xs=s"
    and adjacent: "\<And>i. i<length xs-1 \<Longrightarrow> R (xs!i) (xs!Suc i)"
    and edge: "R s s'"
  shows "\<And>i. i<length (xs@[s'])-1 \<Longrightarrow> R ((xs@[s'])!i) ((xs@[s'])!Suc i)"
proof -
  fix i assume bound: "i<length (xs@[s'])-1"
  have i: "i<length xs" using bound by simp
  show "R ((xs@[s'])!i) ((xs@[s'])!Suc i)"
  proof (cases "Suc i<length xs")
    case True
    have old: "i<length xs-1" using True by arith
    show ?thesis using adjacent[OF old] i True by (simp add: nth_append)
  next
    case False
    have end_index: "Suc i=length xs" using i False by arith
    have last_index: "i=length xs-1" using end_index by arith
    have old_last: "xs!i=s" using last ne by (simp add: last_index last_conv_nth)
    show ?thesis using edge i by (simp add: nth_append end_index old_last)
  qed
qed

lemma adjacent_composes:
  assumes compose: "\<And>x y z m n. R m x y \<Longrightarrow> R n y z \<Longrightarrow> R (m+n) x z"
    and adjacent: "\<And>k. k<length xs-1 \<Longrightarrow> R 1 (xs!k) (xs!Suc k)"
  shows "\<And>i j. i<j \<Longrightarrow> j<length xs \<Longrightarrow> R (j-i) (xs!i) (xs!j)"
proof -
  fix i j
  show "i<j \<Longrightarrow> j<length xs \<Longrightarrow> R (j-i) (xs!i) (xs!j)"
  proof (induction j arbitrary: i)
    case 0 then show ?case by simp
  next
    case (Suc j)
    have edge: "R 1 (xs!j) (xs!Suc j)"
      by (rule adjacent) (use Suc.prems in arith)
    show ?case
    proof (cases "i=j")
      case True then show ?thesis using edge by simp
    next
      case False
      have ij: "i<j" using False Suc.prems(1) by arith
      have previous: "R (j-i) (xs!i) (xs!j)"
        by (rule Suc.IH[OF ij]) (use Suc.prems(2) in arith)
      have result: "R ((j-i)+1) (xs!i) (xs!Suc j)" by (rule compose[OF previous edge])
      have "Suc j-i=(j-i)+1" using ij by arith
      then show ?thesis using result by simp
    qed
  qed
qed

end
