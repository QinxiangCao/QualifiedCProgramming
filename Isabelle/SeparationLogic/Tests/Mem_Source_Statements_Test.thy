(* Generated from Rocq source statements, not target statements. *)
theory Mem_Source_Statements_Test imports "SimpleC_SL.Mem" begin
abbreviation source_In where "source_In x xs \<equiv> x \<in> set xs"
lemma source_statement_empty_mem_empty:
  shows "mem_empty empty_mem"
  by (rule Mem.empty_mem_empty; blast)

lemma source_statement_mem_empty_IS_empty_mem:
  fixes m
  assumes source_1: "mem_empty m"
  shows "f_eq m empty_mem"
  by (rule Mem.mem_empty_IS_empty_mem[where ?m.0="m"]; insert source_1; blast)

lemma source_statement_single_mem_single:
  fixes p n
  shows "mem_single (single_byte_mem p n) p n"
  by (rule Mem.single_mem_single[where ?p.0="p" and ?n.0="n"]; blast)

lemma source_statement_mem_join_comm:
  fixes m1 m2 m
  assumes source_1: "mem_join m1 m2 m"
  shows "mem_join m2 m1 m"
  by (rule Mem.mem_join_comm[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m"]; insert source_1; blast)

lemma source_statement_mem_join_assoc1:
  fixes m1 m2 m3 m23 m123
  assumes source_1: "mem_join m2 m3 m23"
    and source_2: "mem_join m1 m23 m123"
  shows "(\<exists>m12. mem_join m1 m2 m12 \<and> mem_join m12 m3 m123)"
  by (rule Mem.mem_join_assoc1; insert source_1 source_2; blast)

lemma source_statement_mem_join_assoc2:
  fixes m1 m2 m3 m12 m123
  assumes source_1: "mem_join m1 m2 m12"
    and source_2: "mem_join m12 m3 m123"
  shows "(\<exists>m23. mem_join m2 m3 m23 \<and> mem_join m1 m23 m123)"
  by (rule Mem.mem_join_assoc2; insert source_1 source_2; blast)

lemma source_statement_mem_join_emp1:
  fixes m
  shows "mem_join empty_mem m m"
  by (rule Mem.mem_join_emp1[where ?m.0="m"]; blast)

lemma source_statement_mem_join_emp2:
  fixes m
  shows "mem_join m empty_mem m"
  by (rule Mem.mem_join_emp2[where ?m.0="m"]; blast)

lemma source_statement_mem_join_eq_inv1:
  fixes m1 m1' m2 m2' m m'
  assumes source_1: "f_eq m2 m2'"
    and source_2: "f_eq m m'"
    and source_3: "mem_join m1 m2 m"
    and source_4: "mem_join m1' m2' m'"
  shows "f_eq m1 m1'"
  by (rule Mem.mem_join_eq_inv1[where ?m1.0="m1" and ?m1'.0="m1'" and ?m2.0="m2" and ?m2'.0="m2'" and ?m.0="m" and ?m'.0="m'"]; insert source_1 source_2 source_3 source_4; blast)

lemma source_statement_mem_join_eq_inv2:
  fixes m1 m1' m2 m2' m m'
  assumes source_1: "f_eq m1 m1'"
    and source_2: "f_eq m m'"
    and source_3: "mem_join m1 m2 m"
    and source_4: "mem_join m1' m2' m'"
  shows "f_eq m2 m2'"
  by (rule Mem.mem_join_eq_inv2[where ?m1.0="m1" and ?m1'.0="m1'" and ?m2.0="m2" and ?m2'.0="m2'" and ?m.0="m" and ?m'.0="m'"]; insert source_1 source_2 source_3 source_4; blast)

lemma source_statement_mem_join_None1:
  fixes m1 m2 m p
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m1 p = Noperm"
  shows "m p = m2 p"
  by (rule Mem.mem_join_None1[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m" and ?p.0="p"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_None2:
  fixes m1 m2 m p
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m2 p = Noperm"
  shows "m p = m1 p"
  by (rule Mem.mem_join_None2[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m" and ?p.0="p"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_None3:
  fixes m1 m2 m p
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m p = Noperm"
  shows "m1 p = Noperm \<and> m2 p = Noperm"
  by (rule Mem.mem_join_None3[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m" and ?p.0="p"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_Some1:
  fixes m1 m2 m p
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m1 p = Noninit"
  shows "m2 p = Noperm \<and> m p = Noninit"
  by (rule Mem.mem_join_Some1[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m" and ?p.0="p"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_Some2:
  fixes m1 m2 m p
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m2 p = Noninit"
  shows "m1 p = Noperm \<and> m p = Noninit"
  by (rule Mem.mem_join_Some2[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m" and ?p.0="p"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_Some3:
  fixes m1 m2 m p n
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m1 p = value n"
  shows "m2 p = Noperm \<and> m p = value n"
  by (rule Mem.mem_join_Some3[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m" and ?p.0="p"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_Some4:
  fixes m1 m2 m p n
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m2 p = value n"
  shows "m1 p = Noperm \<and> m p = value n"
  by (rule Mem.mem_join_Some4[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m" and ?p.0="p"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_Some6:
  fixes m1 m2 m p n
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m p = value n"
  shows "(m1 p = value n \<and> m2 p = Noperm) \<or> (m1 p = Noperm \<and> m2 p = value n)"
  by (rule Mem.mem_join_Some6[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m" and ?p.0="p" and ?n.0="n"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_Some5:
  fixes m1 m2 m p
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m p = Noninit"
  shows "(m1 p = Noninit \<and> m2 p = Noperm) \<or> (m1 p = Noperm \<and> m2 p = Noninit)"
  by (rule Mem.mem_join_Some5[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m" and ?p.0="p"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_update1:
  fixes m1 m1' m2 m m' p n0
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m1 p = value n0"
    and source_3: "((\<forall>p'. p' \<noteq> p \<longrightarrow> m1 p' = m1' p'))"
    and source_4: "m' p = m1' p"
    and source_5: "((\<forall>p'. p' \<noteq> p \<longrightarrow> m p' = m' p'))"
  shows "mem_join m1' m2 m'"
  by (rule Mem.mem_join_update1[where ?m1.0="m1" and ?m1'.0="m1'" and ?m2.0="m2" and ?m.0="m" and ?m'.0="m'" and ?p.0="p" and ?n0.0="n0"]; insert source_1 source_2 source_3 source_4 source_5; blast)

lemma source_statement_mem_join_update2:
  fixes m1 m1' m2 m m' p
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m1 p = Noninit"
    and source_3: "((\<forall>p'. p' \<noteq> p \<longrightarrow> m1 p' = m1' p'))"
    and source_4: "m' p = m1' p"
    and source_5: "((\<forall>p'. p' \<noteq> p \<longrightarrow> m p' = m' p'))"
  shows "mem_join m1' m2 m'"
  by (rule Mem.mem_join_update2[where ?m1.0="m1" and ?m1'.0="m1'" and ?m2.0="m2" and ?m.0="m" and ?m'.0="m'" and ?p.0="p"]; insert source_1 source_2 source_3 source_4 source_5; blast)

lemma source_statement_mem_join_update_None1:
  fixes m1 m1' m2 m m' p
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "m p = Noperm"
    and source_3: "((\<forall>p'. p' \<noteq> p \<longrightarrow> m1 p' = m1' p'))"
    and source_4: "m' p = m1' p"
    and source_5: "((\<forall>p'. p' \<noteq> p \<longrightarrow> m p' = m' p'))"
  shows "mem_join m1' m2 m'"
  by (rule Mem.mem_join_update_None1[where ?m1.0="m1" and ?m1'.0="m1'" and ?m2.0="m2" and ?m.0="m" and ?m'.0="m'" and ?p.0="p"]; insert source_1 source_2 source_3 source_4 source_5; blast)

lemma source_statement_mem_join_update_list:
  fixes m1 m1' m2 m m' ps
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "((\<forall>p. source_In p ps \<longrightarrow> m p = Noperm))"
    and source_3: "((\<forall>p. source_In p ps \<longrightarrow> m1' p = m' p))"
    and source_4: "((\<forall>p. \<not> source_In p ps \<longrightarrow> m1 p = m1' p))"
    and source_5: "((\<forall>p. \<not> source_In p ps \<longrightarrow> m p = m' p))"
  shows "mem_join m1' m2 m'"
  by (rule Mem.mem_join_update_list[where ?m1.0="m1" and ?m1'.0="m1'" and ?m2.0="m2" and ?m.0="m" and ?m'.0="m'" and ?ps.0="ps"]; insert source_1 source_2 source_3 source_4 source_5; blast)

lemma source_statement_mem_join_update_range:
  fixes m1 m1' m2 m m' p1 p2
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "((\<forall>p. p \<ge> p1 \<longrightarrow> p < p2 \<longrightarrow> m p = Noperm))"
    and source_3: "((\<forall>p. p \<ge> p1 \<longrightarrow> p < p2 \<longrightarrow> m1' p = m' p))"
    and source_4: "((\<forall>p. (p < p1 \<or> p \<ge> p2) \<longrightarrow> m1 p = m1' p))"
    and source_5: "((\<forall>p. (p < p1 \<or> p \<ge> p2) \<longrightarrow> m p = m' p))"
  shows "mem_join m1' m2 m'"
  by (rule Mem.mem_join_update_range[where ?m1.0="m1" and ?m1'.0="m1'" and ?m2.0="m2" and ?m.0="m" and ?m'.0="m'" and ?p1.0="p1" and ?p2.0="p2"]; insert source_1 source_2 source_3 source_4 source_5; blast)

lemma source_statement_mem_join_incl_l:
  fixes m1 m2 m
  assumes source_1: "mem_join m1 m2 m"
  shows "mem_incl m1 m"
  by (rule Mem.mem_join_incl_l[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m"]; insert source_1; blast)

lemma source_statement_mem_join_incl_r:
  fixes m1 m2 m
  assumes source_1: "mem_join m1 m2 m"
  shows "mem_incl m2 m"
  by (rule Mem.mem_join_incl_r[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m"]; insert source_1; blast)

lemma source_statement_mem_update_N_in:
  fixes m p v n p'
  assumes source_1: "p' \<ge> p"
    and source_2: "p' < p + n"
  shows "mem_update_N m p v n p' = value v"
  by (rule Mem.mem_update_N_in[where ?m.0="m" and ?p.0="p" and ?v.0="v" and ?n.0="n" and ?p'.0="p'"]; insert source_1 source_2; blast)

lemma source_statement_mem_update_N_notin:
  fixes m p v n p'
  assumes source_1: "p' < p \<or> p' \<ge> p + n"
  shows "mem_update_N m p v n p' = m p'"
  by (rule Mem.mem_update_N_notin[where ?m.0="m" and ?p.0="p" and ?v.0="v" and ?n.0="n" and ?p'.0="p'"]; insert source_1; blast)

lemma source_statement_single_mem_get_eq:
  fixes x v
  shows "(single_byte_mem x v) x = value v"
  by (rule Mem.single_mem_get_eq[where ?x.0="x" and ?v.0="v"]; blast)

lemma source_statement_single_mem_get_neq:
  fixes x v y
  assumes source_1: "x \<noteq> y"
  shows "(single_byte_mem x v) y \<noteq> value v"
  by (rule Mem.single_mem_get_neq[where ?x.0="x" and ?v.0="v" and ?y.0="y"]; insert source_1; blast)

lemma source_statement_mem_join_emp:
  shows "mem_join empty_mem empty_mem empty_mem"
  by (rule Mem.mem_join_emp; blast)

lemma source_statement_mem_empty_IS_empty_mem':
  fixes m
  assumes source_1: "mem_empty m"
  shows "m = empty_mem"
  by (rule Mem.mem_empty_IS_empty_mem'[where ?m.0="m"]; insert source_1; blast)

lemma source_statement_mem_join_emp_l:
  fixes m m1
  assumes source_1: "mem_join empty_mem m m1"
  shows "m1 = m"
  by (rule Mem.mem_join_emp_l[where ?m.0="m" and ?m1.0="m1"]; insert source_1; blast)

lemma source_statement_mem_join_emp_r:
  fixes m m1
  assumes source_1: "mem_join m empty_mem m1"
  shows "m1 = m"
  by (rule Mem.mem_join_emp_r[where ?m.0="m" and ?m1.0="m1"]; insert source_1; blast)

lemma source_statement_mem_join_eq:
  fixes m1 m2 m m'
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "mem_join m1 m2 m'"
  shows "m = m'"
  by (rule Mem.mem_join_eq[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m" and ?m'.0="m'"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_eq_l:
  fixes m1 m1' m2 m
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "mem_join m1' m2 m"
  shows "m1 = m1'"
  by (rule Mem.mem_join_eq_l[where ?m1.0="m1" and ?m1'.0="m1'" and ?m2.0="m2" and ?m.0="m"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_eq_r:
  fixes m1 m2 m2' m
  assumes source_1: "mem_join m1 m2 m"
    and source_2: "mem_join m1 m2' m"
  shows "m2 = m2'"
  by (rule Mem.mem_join_eq_r[where ?m1.0="m1" and ?m2.0="m2" and ?m2'.0="m2'" and ?m.0="m"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_Some_eq_l:
  fixes m1 m2 m3 x v1 v2
  assumes source_1: "mem_join m1 m2 m3"
    and source_2: "m1 x = value v1"
    and source_3: "m3 x = value v2"
  shows "v2 = v1"
  by (rule Mem.mem_join_Some_eq_l[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3" and ?x.0="x" and ?v1.0="v1" and ?v2.0="v2"]; insert source_1 source_2 source_3; blast)

lemma source_statement_mem_join_Some_eq_r:
  fixes m1 m2 m3 x v1 v2
  assumes source_1: "mem_join m1 m2 m3"
    and source_2: "m2 x = value v1"
    and source_3: "m3 x = value v2"
  shows "v2 = v1"
  by (rule Mem.mem_join_Some_eq_r[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3" and ?x.0="x" and ?v1.0="v1" and ?v2.0="v2"]; insert source_1 source_2 source_3; blast)

lemma source_statement_mem_join_None:
  fixes m1 m2 m3 x
  assumes source_1: "mem_join m1 m2 m3"
    and source_2: "m3 x = Noperm"
  shows "m1 x = Noperm \<and> m2 x = Noperm"
  by (rule Mem.mem_join_None[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3" and ?x.0="x"]; insert source_1 source_2; blast)

lemma source_statement_mem_update_eq:
  fixes m x v
  shows "(mem_byte_update m x v) x = value v"
  by (rule Mem.mem_update_eq[where ?m.0="m" and ?v.0="v"]; blast)

lemma source_statement_mem_update_neq:
  fixes m x v x'
  assumes source_1: "x' \<noteq> x"
  shows "(mem_byte_update m x v) x' = m x'"
  by (rule Mem.mem_update_neq[where ?m.0="m" and ?v.0="v"]; insert source_1; blast)

lemma source_statement_mem_update_single_eq:
  fixes x v v0
  shows "(mem_byte_update (single_byte_mem x v) x v0) = single_byte_mem x v0"
  by (rule Mem.mem_update_single_eq[where ?x.0="x" and ?v.0="v" and ?v0.0="v0"]; blast)

lemma source_statement_mem_update_unfold:
  fixes m m' x v
  assumes source_1: "m' x = value v"
    and source_2: "((\<forall>p'. p' \<noteq> x \<longrightarrow> m p' = m' p'))"
  shows "m' = mem_byte_update m x v"
  by (rule Mem.mem_update_unfold[where ?m.0="m" and ?m'.0="m'" and ?x.0="x" and ?v.0="v"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_mem_update_l:
  fixes m1 m2 m3 x v
  assumes source_1: "mem_join m1 m2 m3"
    and source_2: "m1 x \<noteq> Noperm"
  shows "mem_join (mem_byte_update m1 x v) m2 (mem_byte_update m3 x v)"
  by (rule Mem.mem_join_mem_update_l[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3" and ?x.0="x" and ?v.0="v"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_mem_update_l':
  fixes m1 m2 m3 x v
  assumes source_1: "mem_join m1 m2 m3"
    and source_2: "m3 x= Noperm"
  shows "mem_join (mem_byte_update m1 x v) m2 (mem_byte_update m3 x v)"
  by (rule Mem.mem_join_mem_update_l'[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3" and ?x.0="x" and ?v.0="v"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_single_mem_update_l:
  fixes m p v
  assumes source_1: "m p = Noperm"
  shows "mem_join m (single_byte_mem p v) (mem_byte_update m p v)"
  by (rule Mem.mem_join_single_mem_update_l[where ?m.0="m" and ?p.0="p" and ?v.0="v"]; insert source_1; blast)

lemma source_statement_mem_join_single_mem_remove_l:
  fixes m p v m1
  assumes source_1: "mem_join m (single_byte_mem p v) m1"
  shows "m = (mem_remove m1 p )"
  by (rule Mem.mem_join_single_mem_remove_l[where ?m.0="m" and ?p.0="p" and ?v.0="v" and ?m1.0="m1"]; insert source_1; blast)

lemma source_statement_mem_remove_eq:
  fixes m x
  shows "mem_remove m x x = Noperm"
  by (rule Mem.mem_remove_eq[where ?m.0="m"]; blast)

lemma source_statement_mem_remove_neq:
  fixes m x x'
  assumes source_1: "x' \<noteq> x"
  shows "mem_remove m x x' = m x'"
  by (rule Mem.mem_remove_neq[where ?m.0="m"]; insert source_1; blast)

lemma source_statement_mem_remove_unfold:
  fixes m m' x
  assumes source_1: "m' x = Noperm"
    and source_2: "((\<forall>p'. p' \<noteq> x \<longrightarrow> m p' = m' p'))"
  shows "m' = mem_remove m x"
  by (rule Mem.mem_remove_unfold[where ?m.0="m" and ?m'.0="m'" and ?x.0="x"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_mem_remove_l:
  fixes m1 m2 m3 x
  assumes source_1: "mem_join m1 m2 m3"
    and source_2: "m1 x \<noteq> Noperm"
  shows "mem_join (mem_remove m1 x) m2 (mem_remove m3 x)"
  by (rule Mem.mem_join_mem_remove_l[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3" and ?x.0="x"]; insert source_1 source_2; blast)

lemma source_statement_mem_get_single_mem_sub:
  fixes m x v
  assumes source_1: "m x = value v"
  shows "sub (single_byte_mem x v) m"
  by (rule Mem.mem_get_single_mem_sub[where ?m.0="m" and ?x.0="x" and ?v.0="v"]; insert source_1; blast)

lemma source_statement_disjoint_comm:
  fixes m1 m2
  assumes source_1: "disjoint m1 m2"
  shows "disjoint m2 m1"
  by (rule Mem.disjoint_comm; insert source_1; blast)

lemma source_statement_disjoint_merge_mem_join:
  fixes m1 m2
  assumes source_1: "disjoint m1 m2"
  shows "mem_join m1 m2 (merge m1 m2)"
  by (rule Mem.disjoint_merge_mem_join; insert source_1; blast)

lemma source_statement_sub_minus_mem_join:
  fixes m1 m2
  assumes source_1: "sub m1 m2"
  shows "mem_join m1 (minus m2 m1) m2"
  by (rule Mem.sub_minus_mem_join[where ?m1.0="m1" and ?m2.0="m2"]; insert source_1; blast)

lemma source_statement_mem_join_sub_l:
  fixes m1 m2 m
  assumes source_1: "mem_join m1 m2 m"
  shows "sub m1 m"
  by (rule Mem.mem_join_sub_l; insert source_1; blast)

lemma source_statement_sub_merge_sub:
  fixes m1 m2 m
  assumes source_1: "sub m1 m"
    and source_2: "sub m2 m"
  shows "sub (merge m1 m2) m"
  by (rule Mem.sub_merge_sub[where ?m1.0="m1" and ?m2.0="m2" and ?m.0="m"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_disjoint_l_ex:
  fixes m1 m2 m3 m4 m
  assumes source_1: "disjoint m1 m3"
    and source_2: "mem_join m1 m2 m"
    and source_3: "mem_join m3 m4 m"
  shows "(\<exists>m5 m6. mem_join m1 m3 m5 \<and> mem_join m5 m6 m)"
  by (rule Mem.mem_join_disjoint_l_ex[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3" and ?m4.0="m4" and ?m.0="m"]; insert source_1 source_2 source_3; blast)

lemma source_statement_mem_join_disjoint:
  fixes m1 m2 m3
  assumes source_1: "mem_join m1 m2 m3"
  shows "disjoint m1 m2"
  by (rule Mem.mem_join_disjoint; insert source_1; blast)

lemma source_statement_disjoint_mem_join_l:
  fixes m1 m2 m3 m4
  assumes source_1: "disjoint m1 m4"
    and source_2: "mem_join m2 m3 m4"
  shows "disjoint m1 m2"
  by (rule Mem.disjoint_mem_join_l[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3" and ?m4.0="m4"]; insert source_1 source_2; blast)

lemma source_statement_disjoint_mem_join_r:
  fixes m1 m2 m3 m4
  assumes source_1: "disjoint m1 m4"
    and source_2: "mem_join m2 m3 m4"
  shows "disjoint m1 m3"
  by (rule Mem.disjoint_mem_join_r[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3" and ?m4.0="m4"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_eqmerge:
  fixes m1 m2 m3
  assumes source_1: "mem_join m1 m2 m3"
  shows "m3 = merge m1 m2"
  by (rule Mem.mem_join_eqmerge[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3"]; insert source_1; blast)

lemma source_statement_mem_join_merge_assoc_l:
  fixes m1 m2 m3 m4
  assumes source_1: "disjoint m1 m2"
    and source_2: "mem_join (merge m1 m2) m3 m4"
  shows "mem_join m1 (merge m2 m3) m4"
  by (rule Mem.mem_join_merge_assoc_l[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3" and ?m4.0="m4"]; insert source_1 source_2; blast)

lemma source_statement_mem_join_merge_assoc_r:
  fixes m1 m2 m3 m4
  assumes source_1: "disjoint m2 m3"
    and source_2: "mem_join m1 (merge m2 m3) m4"
  shows "mem_join (merge m1 m2) m3 m4"
  by (rule Mem.mem_join_merge_assoc_r[where ?m1.0="m1" and ?m2.0="m2" and ?m3.0="m3" and ?m4.0="m4"]; insert source_1 source_2; blast)


lemma source_body_address_decisions:
  "addr_eqb x y = (x=y)"
  "addr_dec x y = (x=y)"
  "byte_eqb b c = (b=c)"
  by (simp_all add: addr_eqb_def addr_dec_def byte_eqb_def)

lemma source_body_mem_var_eqb:
  "mem_var_eqb a b \<longleftrightarrow> a=b"
  by (cases a; cases b; simp add: byte_eqb_def)

lemma source_body_cell_join:
  "cell_join a b c \<longleftrightarrow>
    (a=Noperm \<and> b=Noperm \<and> c=Noperm) \<or>
    (a=Noperm \<and> b=Noninit \<and> c=Noninit) \<or>
    (a=Noninit \<and> b=Noperm \<and> c=Noninit) \<or>
    (\<exists>n. a=Noperm \<and> b=value n \<and> c=value n) \<or>
    (\<exists>n. a=value n \<and> b=Noperm \<and> c=value n)"
  by (cases a; cases b; cases c; auto intro: cell_join.intros elim: cell_join.cases)

lemma source_body_mem_join:
  "mem_join m1 m2 m \<longleftrightarrow> (\<forall>p.
    (m1 p=Noperm \<and> m2 p=Noperm \<and> m p=Noperm) \<or>
    (m1 p=Noperm \<and> m2 p=Noninit \<and> m p=Noninit) \<or>
    (m1 p=Noninit \<and> m2 p=Noperm \<and> m p=Noninit) \<or>
    (\<exists>n. m1 p=Noperm \<and> m2 p=value n \<and> m p=value n) \<or>
    (\<exists>n. m1 p=value n \<and> m2 p=Noperm \<and> m p=value n))"
  by (simp only: mem_join_def source_body_cell_join)

lemma source_body_updates:
  "empty_mem p = Noperm"
  "single_byte_mem p n q = (if addr_eqb q p then value n else Noperm)"
  "single_Noninit_mem p q = (if addr_eqb q p then Noninit else Noperm)"
  "mem_byte_update m p n q = (if addr_eqb q p then value n else m q)"
  "mem_noninit_update m p q = (if addr_eqb q p then Noninit else m q)"
  "mem_remove m p q = (if addr_eqb q p then Noperm else m q)"
  by (simp_all add: empty_mem_def single_byte_mem_def single_Noninit_mem_def
    mem_byte_update_def mem_noninit_update_def mem_remove_def addr_eqb_def)

lemma source_body_merge:
  "merge m1 m2 p = (case (m1 p,m2 p) of
     (value b,_) \<Rightarrow> value b
   | (Noninit,value b) \<Rightarrow> value b
   | (Noninit,_) \<Rightarrow> Noninit
   | (Noperm,_) \<Rightarrow> m2 p)"
  by (cases "m1 p"; cases "m2 p"; simp add: merge_def)

lemma source_body_minus:
  "minus m1 m2 p = (case (m1 p,m2 p) of
     (value b,Noperm) \<Rightarrow> value b
   | (Noninit,Noperm) \<Rightarrow> Noninit
   | _ \<Rightarrow> Noperm)"
  by (cases "m1 p"; cases "m2 p"; simp add: minus_def)

lemma source_statement_mem_join_congr:
  "f_eq m1 m1' \<Longrightarrow> f_eq m2 m2' \<Longrightarrow> f_eq m m' \<Longrightarrow>
   (mem_join m1 m2 m \<longleftrightarrow> mem_join m1' m2' m')"
  by (rule Mem.mem_join_congr[proper_rule])

lemma source_body_update_list:
  "mem_update_list m [] ns = m"
  "mem_update_list m ps [] = m"
  "mem_update_list m (p#ps) (n#ns) = (case n of
     Some b \<Rightarrow> mem_byte_update (mem_update_list m ps ns) p b
   | None \<Rightarrow> mem_noninit_update (mem_update_list m ps ns) p)"
  subgoal by (cases ns) simp_all
  subgoal by (cases ps) simp_all
  subgoal by (cases n) simp_all
  done

lemma source_body_sequence:
  "Z_seq_nat p 0 = []"
  "Z_seq_nat p (Suc n) = p # Z_seq_nat (p+1) n"
  "Z_seq p z = Z_seq_nat p (nat z)"
  "mem_update_N m p v z = mem_update_list m (Z_seq p z) (replicate (nat z) (Some v))"
  by (simp_all add: Z_seq_def mem_update_N_def)

lemma source_body_predicates:
  "mem_empty m \<longleftrightarrow> (\<forall>p. m p=Noperm)"
  "mem_single m p n \<longleftrightarrow> m p=value n \<and> (\<forall>q. q\<noteq>p \<longrightarrow> m q=Noperm)"
  "mem_incl m1 m2 \<longleftrightarrow> (\<forall>p. m1 p\<noteq>Noperm \<longrightarrow> m2 p=m1 p)"
  "sub m1 m2 \<longleftrightarrow> (\<forall>p. m1 p\<noteq>Noperm \<longrightarrow> m2 p=m1 p)"
  "disjoint m1 m2 \<longleftrightarrow> (\<forall>p. m1 p=Noperm \<or> m2 p=Noperm)"
  by (simp_all add: mem_empty_def mem_single_def mem_incl_def sub_def disjoint_def)

ML \<open>
  val _ = if @{typ Mem.addr} = @{typ int} andalso @{typ Mem.byte} = @{typ int}
    andalso @{typ Mem.mem} = @{typ "int \<Rightarrow> mem_var"} then ()
    else error "Mem source carrier mismatch";
  val SOME sugar = Ctr_Sugar.ctr_sugar_of @{context} @{type_name mem_var};
  val _ = if map (fst o dest_Const) (#ctrs sugar) =
    [@{const_name Noperm},@{const_name Noninit},@{const_name value}] then ()
    else error "Mem constructor order mismatch";
\<close>

end
