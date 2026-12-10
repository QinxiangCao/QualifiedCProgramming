theory Destruct_Method_Test
  imports TraceLib.CommonTactics
begin

lemma conjunction_named_fields:
  assumes H: "A \<and> B"
  shows "B \<and> A"
proof (my_destruct H)
  case step
  show ?thesis using step.H step.H0 by blast
qed

lemma disjunction_order:
  assumes H: "A \<or> B" and left: "A \<Longrightarrow> C" and right: "B \<Longrightarrow> C"
  shows C
proof (my_destruct H)
  case step
  show ?thesis by (rule left[OF step.H])
next
  case condition1
  show ?thesis by (rule right[OF condition1.H])
qed

lemma existential_witness:
  assumes H: "\<exists>x::nat. A x \<and> B x"
  shows "\<exists>x. B x \<and> A x"
  apply (my_destruct H)
  subgoal for x by (intro exI[where x=x]) blast
  done

lemma atomic_noop:
  assumes H: A
  shows A
  apply (my_destruct H)
  apply (tactic \<open>fn st => if Method.detect_closure_state st orelse
      (Thm.nprems_of st=1 andalso Thm.term_of (Thm.cprem_of st 1) aconv @{prop A})
    then all_tac st else error "Atomic my_destruct must leave the goal unchanged"\<close>)
  by (rule H)

lemma unrelated_contradiction:
  assumes H: A and N: "\<not>B" and Y: B
  shows C
  by (my_destruct H)

lemma constructor_discrimination:
  assumes H: "Some (0::nat)=None"
  shows C
  by (my_destruct H)

lemma implication_contradiction:
  assumes H: "A \<and> (A \<longrightarrow> False)"
  shows C
  by (my_destruct H)

end
