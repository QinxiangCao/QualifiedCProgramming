theory Floyd
  imports Algorithm_MapLib "GraphLib.floyd"
begin

record 'v St =
  dist :: "'v \<times> 'v \<Rightarrow> int option"

locale Floyd_Operations = Mapping eq_dec + WeightedEPath_Operations pg pd weight
  for eq_dec :: "'v \<times> 'v \<Rightarrow> 'v \<times> 'v \<Rightarrow> bool"
    and pg :: "('g,'v,'e) graph_data" and pd :: "('g,'v,'e,'p) path_data"
    and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" +
  fixes g :: 'g
begin

definition update_dist :: "'v \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> ('v St,unit) program" where
  "update_dist i j k = update' (\<lambda>s. s\<lparr>dist :=
    ((i,j) !-> Z_op_min (dist s (i,j)) (Z_op_plus (dist s (i,k)) (dist s (k,j))); dist s)\<rparr>)"

definition Floyd_i :: "'v \<Rightarrow> 'v \<Rightarrow> ('v St,unit) program" where
  "Floyd_i k i = forset (vvalid g) (\<lambda>j. update_dist i j k)"

definition Floyd_k :: "'v \<Rightarrow> ('v St,unit) program" where
  "Floyd_k k = forset (vvalid g) (Floyd_i k)"

definition Floyd :: "('v St,unit) program" where
  "Floyd = forset (vvalid g) Floyd_k"

definition Floyd_loop_invariant :: "('v \<Rightarrow> bool) \<Rightarrow> 'v St \<Rightarrow> bool" where
  "Floyd_loop_invariant done s \<longleftrightarrow> (\<forall>u v. vvalid g u \<longrightarrow> vvalid g v \<longrightarrow>
    min_value_weight_epath_in_vset g u v done (dist s (u,v)))"

definition distance_correct :: "'v St \<Rightarrow> bool" where
  "distance_correct s \<longleftrightarrow> (\<forall>u v. vvalid g u \<longrightarrow> vvalid g v \<longrightarrow>
    min_value_weight_epath g u v (dist s (u,v)))"

definition initialized_state :: "'v St \<Rightarrow> bool" where
  "initialized_state s \<longleftrightarrow> Floyd_loop_invariant (\<lambda>_. False) s"

unbundle proper_relation_syntax

lemma Floyd_loop_invariant_Proper:
  "Proper (Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>)) Floyd_loop_invariant"
  by (simp add: isabelle_predicate_equivalence Proper_def respectful_def)

definition Floyd_j_loop_invariant ::
  "('v \<Rightarrow> bool) \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> 'v St \<Rightarrow> bool" where
  "Floyd_j_loop_invariant done_k k done_i i done_j s \<longleftrightarrow>
    (\<forall>u v. vvalid g u \<longrightarrow> vvalid g v \<longrightarrow>
      (done_j v \<and> u=i \<longrightarrow> min_value_weight_epath_in_vset g u v (\<lambda>x. done_k x \<or> x=k) (dist s (u,v))) \<and>
      (done_i u \<longrightarrow> min_value_weight_epath_in_vset g u v (\<lambda>x. done_k x \<or> x=k) (dist s (u,v))) \<and>
      ((\<not> done_j v \<or> u\<noteq>i) \<and> \<not> done_i u \<longrightarrow> min_value_weight_epath_in_vset g u v done_k (dist s (u,v))))"

lemma Floyd_j_loop_invariant_Proper:
  "Proper (Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>)) (Floyd_j_loop_invariant done_k k done_i i)"
  by (simp add: isabelle_predicate_equivalence Proper_def respectful_def)

definition Floyd_i_loop_invariant ::
  "('v \<Rightarrow> bool) \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> 'v St \<Rightarrow> bool" where
  "Floyd_i_loop_invariant done_k k done_i s \<longleftrightarrow>
    (\<forall>u v. vvalid g u \<longrightarrow> vvalid g v \<longrightarrow>
      (done_i u \<longrightarrow> min_value_weight_epath_in_vset g u v (\<lambda>x. done_k x \<or> x=k) (dist s (u,v))) \<and>
      (\<not> done_i u \<longrightarrow> min_value_weight_epath_in_vset g u v done_k (dist s (u,v))))"

lemma Floyd_i_loop_invariant_Proper:
  "Proper (Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>)) (Floyd_i_loop_invariant done_k k)"
  by (simp add: isabelle_predicate_equivalence Proper_def respectful_def)

end

locale Floyd_Context = Floyd_Operations eq_dec pg pd weight g +
  Destruct1nPath pg pd empty_path single_path concat_path destruct_1n_path
  for eq_dec :: "'v \<times> 'v \<Rightarrow> 'v \<times> 'v \<Rightarrow> bool"
    and pg :: "('g,'v,'e) graph_data" and pd :: "('g,'v,'e,'p) path_data"
    and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" and g :: 'g
    and empty_path :: "'v \<Rightarrow> 'p" and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and destruct_1n_path :: "'g \<Rightarrow> 'p \<Rightarrow> ('p,'e,'v) PathConsView" +
  fixes gvalid :: "'g \<Rightarrow> bool"
  assumes UD: "StepUniqueDirected pg gvalid" and G: "gvalid g"
    and EQ: "\<And>x y. eq_dec x y \<longleftrightarrow> x=y"
    and LOOP: "\<And>u p. valid_epath g u p u \<Longrightarrow> Z_op_le (Some 0) (epath_weight g p)"
begin

theorem Floyd_j_body_correct:
  assumes Hi: "vvalid g i" and Hj: "vvalid g j" and Hk: "vvalid g k"
    and NJ: "\<not> done_j j" and NI: "\<not> done_i i"
  shows "Hoare (Floyd_j_loop_invariant done_k k done_i i done_j) (update_dist i j k)
    (\<lambda>_ s. Floyd_j_loop_invariant done_k k done_i i (\<lambda>x. done_j x \<or> x=j) s)"
proof -
  have step: "Floyd_j_loop_invariant done_k k done_i i (\<lambda>x. done_j x \<or> x=j)
    (s\<lparr>dist := t_set (dist s) (i,j) (Z_op_min (dist s (i,j)) (Z_op_plus (dist s (i,k)) (dist s (k,j))))\<rparr>)"
    if INV: "Floyd_j_loop_invariant done_k k done_i i done_j s" for s
  proof -
    have old: "min_value_weight_epath_in_vset g i j done_k (dist s (i,j))"
      using INV Hi Hj NJ NI unfolding Floyd_j_loop_invariant_def by blast
    have ik: "min_value_weight_epath_in_vset g i k done_k (dist s (i,k))"
    proof -
      have E: "min_value_weight_epath_in_vset g i k done_k (dist s (i,k)) =
        min_value_weight_epath_in_vset g i k (\<lambda>x. done_k x \<or> x=k) (dist s (i,k))"
        by (rule floyd_warshall_update_end[OF UD G]; blast intro: LOOP)
      show ?thesis using INV Hi Hk NI E
        unfolding Floyd_j_loop_invariant_def by (cases "done_j k") blast+
    qed
    have kj: "min_value_weight_epath_in_vset g k j done_k (dist s (k,j))"
    proof -
      have E: "min_value_weight_epath_in_vset g k j done_k (dist s (k,j)) =
        min_value_weight_epath_in_vset g k j (\<lambda>x. done_k x \<or> x=k) (dist s (k,j))"
        by (rule floyd_warshall_update_start[OF UD G]; blast intro: LOOP)
      show ?thesis using INV Hk Hj NJ E
        unfolding Floyd_j_loop_invariant_def by (cases "done_i k") blast+
    qed
    have new: "min_value_weight_epath_in_vset g i j (\<lambda>x. done_k x \<or> x=k)
      (Z_op_min (dist s (i,j)) (Z_op_plus (dist s (i,k)) (dist s (k,j))))"
      by (rule floyd_warshall_step_spec[OF UD G]; blast intro: LOOP old ik kj)
    show ?thesis using INV new NI NJ
      unfolding Floyd_j_loop_invariant_def Mapping.t_set_def
      by (auto simp: EQ split: if_splits; blast)
  qed
  show ?thesis using step unfolding update_dist_def Hoare_def update'_def update_def by auto
qed

theorem Floyd_i_body_correct:
  assumes Hi: "vvalid g i" and Hk: "vvalid g k" and NI: "\<not> done_i i"
  shows "Hoare (Floyd_i_loop_invariant done_k k done_i) (Floyd_i k i)
    (\<lambda>_ s. Floyd_i_loop_invariant done_k k (\<lambda>x. done_i x \<or> x=i) s)"
proof -
  have loop: "Hoare (Floyd_j_loop_invariant done_k k done_i i (\<lambda>_. False)) (Floyd_i k i)
    (\<lambda>_ s. Floyd_j_loop_invariant done_k k done_i i (vvalid g) s)"
    unfolding Floyd_i_def
  proof (rule Hoare_forset)
    show "Proper (respectful (=) (respectful (=) (=))) (Floyd_j_loop_invariant done_k k done_i i)"
      by (simp add: Proper_def respectful_def)
  next
    fix processed a
    assume D: "processed \<le> vvalid g" and A: "vvalid g a" and N: "\<not> processed a"
    show "Hoare (Floyd_j_loop_invariant done_k k done_i i processed) (update_dist i a k)
      (\<lambda>_ s. Floyd_j_loop_invariant done_k k done_i i (\<lambda>x. processed x \<or> x=a) s)"
      by (rule Floyd_j_body_correct; (rule Hi | rule A | rule Hk | rule N | rule NI))
  qed
  show ?thesis
  proof (rule StateRelHoare.Hoare_conseq)
    fix s assume I: "Floyd_i_loop_invariant done_k k done_i s"
    show "Floyd_j_loop_invariant done_k k done_i i (\<lambda>_. False) s"
      using I unfolding Floyd_i_loop_invariant_def Floyd_j_loop_invariant_def by auto
  next
    fix a s assume J: "Floyd_j_loop_invariant done_k k done_i i (vvalid g) s"
    show "Floyd_i_loop_invariant done_k k (\<lambda>x. done_i x \<or> x=i) s"
      using J unfolding Floyd_i_loop_invariant_def Floyd_j_loop_invariant_def by auto
  next
    show "Hoare (Floyd_j_loop_invariant done_k k done_i i (\<lambda>_. False)) (Floyd_i k i)
      (\<lambda>_ s. Floyd_j_loop_invariant done_k k done_i i (vvalid g) s)" by (rule loop)
  qed
qed

theorem Floyd_k_body_correct:
  assumes Hk: "vvalid g k"
  shows "Hoare (Floyd_loop_invariant done_k) (Floyd_k k)
    (\<lambda>_ s. Floyd_loop_invariant (\<lambda>x. done_k x \<or> x=k) s)"
proof -
  have loop: "Hoare (Floyd_i_loop_invariant done_k k (\<lambda>_. False)) (Floyd_k k)
    (\<lambda>_ s. Floyd_i_loop_invariant done_k k (vvalid g) s)"
    unfolding Floyd_k_def
  proof (rule Hoare_forset)
    show "Proper (respectful (=) (respectful (=) (=))) (Floyd_i_loop_invariant done_k k)"
      by (simp add: Proper_def respectful_def)
  next
    fix processed a
    assume D: "processed \<le> vvalid g" and A: "vvalid g a" and N: "\<not> processed a"
    show "Hoare (Floyd_i_loop_invariant done_k k processed) (Floyd_i k a)
      (\<lambda>_ s. Floyd_i_loop_invariant done_k k (\<lambda>x. processed x \<or> x=a) s)"
      by (rule Floyd_i_body_correct; (rule A | rule Hk | rule N))
  qed
  show ?thesis
  proof (rule StateRelHoare.Hoare_conseq)
    fix s assume I: "Floyd_loop_invariant done_k s"
    show "Floyd_i_loop_invariant done_k k (\<lambda>_. False) s"
      using I unfolding Floyd_i_loop_invariant_def Floyd_loop_invariant_def by auto
  next
    fix a s assume I: "Floyd_i_loop_invariant done_k k (vvalid g) s"
    show "Floyd_loop_invariant (\<lambda>x. done_k x \<or> x=k) s"
      using I unfolding Floyd_i_loop_invariant_def Floyd_loop_invariant_def by auto
  next
    show "Hoare (Floyd_i_loop_invariant done_k k (\<lambda>_. False)) (Floyd_k k)
      (\<lambda>_ s. Floyd_i_loop_invariant done_k k (vvalid g) s)" by (rule loop)
  qed
qed

end

context Destruct1nPath
begin
context
  fixes g :: 'g and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option"
  assumes SV: "StepValid pg"
begin
interpretation SV: StepValid pg by fact
interpretation M: WeightedEPath_Operations pg pd weight .

lemma valid_epath_end_valid:
  assumes "p \<noteq> []" "valid_epath g u p v"
  shows "vvalid g v"
  using assms by (cases p rule: rev_cases) (auto dest: valid_epath_snoc_inv SV.step_vvalid2)

lemma is_epath_through_universal:
  "(\<lambda>p. is_epath_through_vset g u p v (vvalid g)) = (\<lambda>p. valid_epath g u p v)"
  unfolding fun_eq_iff is_epath_through_vset_def
  by (blast intro: valid_epath_end_valid)

theorem final_state_correct:
  assumes "vvalid g u" "vvalid g v"
    "M.min_value_weight_epath_in_vset g u v (vvalid g) (dist s (u,v))"
  shows "M.min_value_weight_epath g u v (dist s (u,v))"
  using assms(3) unfolding M.min_value_weight_epath_in_vset_def M.min_value_weight_epath_def
    is_epath_through_universal .

end
end

context Floyd_Context
begin
context
  assumes SV: "StepValid pg"
begin

theorem Floyd_correct: "Hoare initialized_state Floyd (\<lambda>_ s. distance_correct s)"
proof -
  have loop: "Hoare (Floyd_loop_invariant (\<lambda>_. False)) Floyd
    (\<lambda>_ s. Floyd_loop_invariant (vvalid g) s)"
    unfolding Floyd_def
  proof (rule Hoare_forset)
    show "Proper (respectful (=) (respectful (=) (=))) Floyd_loop_invariant"
      by (simp add: Proper_def respectful_def)
  next
    fix processed a
    assume D: "processed \<le> vvalid g" and A: "vvalid g a" and N: "\<not> processed a"
    show "Hoare (Floyd_loop_invariant processed) (Floyd_k a)
      (\<lambda>_ s. Floyd_loop_invariant (\<lambda>x. processed x \<or> x=a) s)"
      by (rule Floyd_k_body_correct[OF A])
  qed
  show ?thesis
  proof (rule StateRelHoare.Hoare_conseq)
    show "\<And>s. initialized_state s \<Longrightarrow> Floyd_loop_invariant (\<lambda>_. False) s"
      by (simp add: initialized_state_def)
  next
    fix a s assume I: "Floyd_loop_invariant (vvalid g) s"
    show "distance_correct s"
      unfolding distance_correct_def
    proof (intro allI impI)
      fix u v assume U: "vvalid g u" and V: "vvalid g v"
      have D: "min_value_weight_epath_in_vset g u v (vvalid g) (dist s (u,v))"
        using I U V unfolding Floyd_loop_invariant_def by blast
      show "min_value_weight_epath g u v (dist s (u,v))"
        by (rule final_state_correct[OF SV U V D])
    qed
  next
    show "Hoare (Floyd_loop_invariant (\<lambda>_. False)) Floyd
      (\<lambda>_ s. Floyd_loop_invariant (vvalid g) s)" by (rule loop)
  qed
qed

end

end

end
