theory IterSepcon
  imports "./DerivedRules"
begin

unbundle proper_relation_syntax


text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/ProofTheory/IterSepcon.v
  Rocq SHA-256: F507C2600EFAA600E006A0A42B019C75B33E4D8C9D75B882058B6BEA178BD11C
  Lean: Lean/unifysl/Unifysl/SeparationLogic/ProofTheory/IterSepcon.lean
  Lean SHA-256: 0E682EF610098733DD0A7B53B40A58E4BD0C815303EA921C5416B11F54A06238
\<close>

locale IterSepconAxiomatization_left =
  MinimumLanguage impp + SepconLanguage sepcon + EmpLanguage emp + IterSepconLanguage iter_sepcon + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e
    and iter_sepcon :: "'e list \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes provable_iter_sepcon_derives:
      "\<And>xs. (\<turnstile>\<^sub>p (iter_sepcon xs \<longrightarrow>\<^sub>p foldl sepcon emp xs))"
    and provable_derives_iter_sepcon:
      "\<And>xs. (\<turnstile>\<^sub>p (foldl sepcon emp xs \<longrightarrow>\<^sub>p iter_sepcon xs))"

locale IterSepconDeduction_left =
  SepconLanguage sepcon + EmpLanguage emp + IterSepconLanguage iter_sepcon + Derivable1 derivable1
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e
    and iter_sepcon :: "'e list \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_iter_sepcon_l:
      "\<And>xs. (iter_sepcon xs |-- foldl sepcon emp xs)"
    and derivable1_iter_sepcon_r:
      "\<And>xs. (foldl sepcon emp xs |-- iter_sepcon xs)"

lemma IterSepconDeduction_leftToIterSepconAxiomatization_left:
  assumes DP: "Derivable1FromProvable impp provable derivable1"
    and D: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
  shows "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
proof -
  interpret DP: Derivable1FromProvable impp provable derivable1 by fact
  interpret D: IterSepconDeduction_left sepcon emp iter_sepcon derivable1 by fact
  show ?thesis by standard
    (use D.derivable1_iter_sepcon_l in \<open>simp add: DP.derivable1_provable\<close>,
     use D.derivable1_iter_sepcon_r in \<open>simp add: DP.derivable1_provable\<close>)
qed

register_conversion reg_IterSepconDeduction_left2IterSepconAxiomatization_left D12P_reg_token 20 iter_sepcon_AXL IterSepconDeduction_leftToIterSepconAxiomatization_left

context
  fixes impp provable
  assumes Min: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


lemma provable_iter_sepcon_spec_left:
  fixes iffp (infix "<-->" 50)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and I: "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
  shows "\<turnstile>\<^sub>p (iter_sepcon xs <--> foldl sepcon emp xs)"
proof -
  interpret I: IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable by fact
  have fwd: "\<turnstile>\<^sub>p ((iter_sepcon xs) \<longrightarrow>\<^sub>p (foldl sepcon emp xs))"
    by (rule I.provable_iter_sepcon_derives)
  have bwd: "\<turnstile>\<^sub>p ((foldl sepcon emp xs) \<longrightarrow>\<^sub>p (iter_sepcon xs))"
    by (rule I.provable_derives_iter_sepcon)
  show ?thesis by (rule provables_iffp_intros[OF Min Iff fwd bwd])
qed

lemma provable_iter_sepcon_spec_right:
  fixes iffp (infix "<-->" 50)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
    and I: "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
  shows "\<turnstile>\<^sub>p (iter_sepcon xs <--> foldr sepcon xs emp)"
proof -
  have M: "ProofTheoryPatternsP.Monotonicity impp provable sepcon"
    by (rule sepcon_Mono[OF S])
  have A: "ProofTheoryPatternsP.Associativity impp provable sepcon"
    by (rule sepcon_Assoc[OF Min S])
  have LU: "ProofTheoryPatternsP.LeftUnit impp provable emp sepcon"
    by (rule sepcon_LU[OF Min S E])
  have RU: "ProofTheoryPatternsP.RightUnit impp provable emp sepcon"
    by (rule sepcon_RU[OF E])
  have left: "\<turnstile>\<^sub>p (iter_sepcon xs <--> foldl sepcon emp xs)"
    by (rule provable_iter_sepcon_spec_left[OF Iff I])
  have folds: "\<turnstile>\<^sub>p (foldl sepcon emp xs <--> foldr sepcon xs emp)"
    by (rule P.assoc_fold_left_fold_right_equiv[OF Min Iff M A LU RU])
  have l1: "\<turnstile>\<^sub>p ((iter_sepcon xs) \<longrightarrow>\<^sub>p (foldl sepcon emp xs))"
    by (rule provables_iffp_elim1[OF Min Iff left])
  have l2: "\<turnstile>\<^sub>p ((foldl sepcon emp xs) \<longrightarrow>\<^sub>p (iter_sepcon xs))"
    by (rule provables_iffp_elim2[OF Min Iff left])
  have f1: "\<turnstile>\<^sub>p ((foldl sepcon emp xs) \<longrightarrow>\<^sub>p (foldr sepcon xs emp))"
    by (rule provables_iffp_elim1[OF Min Iff folds])
  have f2: "\<turnstile>\<^sub>p ((foldr sepcon xs emp) \<longrightarrow>\<^sub>p (foldl sepcon emp xs))"
    by (rule provables_iffp_elim2[OF Min Iff folds])
  show ?thesis by (rule provables_iffp_intros[OF Min Iff
        MinimumAxiomatization.aux_minimun_rule02[OF Min l1 f1] MinimumAxiomatization.aux_minimun_rule02[OF Min f2 l2]])
qed

lemma provable_sepcon_iter_sepcon:
  fixes iffp (infix "<-->" 50)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
    and I: "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
  shows "\<turnstile>\<^sub>p ((iter_sepcon xs \<star>\<^sub>p iter_sepcon ys) <--> iter_sepcon (xs @ ys))"
proof -
  interpret S: SepconAxiomatization impp sepcon provable by fact
  have M: "ProofTheoryPatternsP.Monotonicity impp provable sepcon"
    by (rule sepcon_Mono[OF S])
  have A: "ProofTheoryPatternsP.Associativity impp provable sepcon"
    by (rule sepcon_Assoc[OF Min S])
  have LU: "ProofTheoryPatternsP.LeftUnit impp provable emp sepcon"
    by (rule sepcon_LU[OF Min S E])
  have RU: "ProofTheoryPatternsP.RightUnit impp provable emp sepcon"
    by (rule sepcon_RU[OF E])
  have ex: "\<turnstile>\<^sub>p (iter_sepcon xs <--> foldl sepcon emp xs)"
    by (rule provable_iter_sepcon_spec_left[OF Iff I])
  have ey: "\<turnstile>\<^sub>p (iter_sepcon ys <--> foldl sepcon emp ys)"
    by (rule provable_iter_sepcon_spec_left[OF Iff I])
  have ez: "\<turnstile>\<^sub>p (iter_sepcon (xs @ ys) <--> foldl sepcon emp (xs @ ys))"
    by (rule provable_iter_sepcon_spec_left[OF Iff I])
  have ef: "\<turnstile>\<^sub>p ((foldl sepcon emp xs \<star>\<^sub>p foldl sepcon emp ys) <--> foldl sepcon emp (xs @ ys))"
    by (rule P.assoc_prodp_fold_left_equiv[OF Min Iff M A LU RU])
  have x1: "\<turnstile>\<^sub>p ((iter_sepcon xs) \<longrightarrow>\<^sub>p (foldl sepcon emp xs))"
    by (rule provables_iffp_elim1[OF Min Iff ex])
  have x2: "\<turnstile>\<^sub>p ((foldl sepcon emp xs) \<longrightarrow>\<^sub>p (iter_sepcon xs))"
    by (rule provables_iffp_elim2[OF Min Iff ex])
  have y1: "\<turnstile>\<^sub>p ((iter_sepcon ys) \<longrightarrow>\<^sub>p (foldl sepcon emp ys))"
    by (rule provables_iffp_elim1[OF Min Iff ey])
  have y2: "\<turnstile>\<^sub>p ((foldl sepcon emp ys) \<longrightarrow>\<^sub>p (iter_sepcon ys))"
    by (rule provables_iffp_elim2[OF Min Iff ey])
  have z1: "\<turnstile>\<^sub>p ((iter_sepcon (xs @ ys)) \<longrightarrow>\<^sub>p (foldl sepcon emp (xs @ ys)))"
    by (rule provables_iffp_elim1[OF Min Iff ez])
  have z2: "\<turnstile>\<^sub>p ((foldl sepcon emp (xs @ ys)) \<longrightarrow>\<^sub>p (iter_sepcon (xs @ ys)))"
    by (rule provables_iffp_elim2[OF Min Iff ez])
  have f1: "\<turnstile>\<^sub>p ((foldl sepcon emp xs \<star>\<^sub>p foldl sepcon emp ys) \<longrightarrow>\<^sub>p (foldl sepcon emp (xs @ ys)))"
    by (rule provables_iffp_elim1[OF Min Iff ef])
  have f2: "\<turnstile>\<^sub>p ((foldl sepcon emp (xs @ ys)) \<longrightarrow>\<^sub>p (foldl sepcon emp xs \<star>\<^sub>p foldl sepcon emp ys))"
    by (rule provables_iffp_elim2[OF Min Iff ef])
  have to_folds: "\<turnstile>\<^sub>p ((iter_sepcon xs \<star>\<^sub>p iter_sepcon ys) \<longrightarrow>\<^sub>p (foldl sepcon emp xs \<star>\<^sub>p foldl sepcon emp ys))"
    by (rule S.provable_sepcon_mono[OF x1 y1])
  have from_folds: "\<turnstile>\<^sub>p ((foldl sepcon emp xs \<star>\<^sub>p foldl sepcon emp ys) \<longrightarrow>\<^sub>p (iter_sepcon xs \<star>\<^sub>p iter_sepcon ys))"
    by (rule S.provable_sepcon_mono[OF x2 y2])
  have forward: "\<turnstile>\<^sub>p ((iter_sepcon xs \<star>\<^sub>p iter_sepcon ys) \<longrightarrow>\<^sub>p (iter_sepcon (xs @ ys)))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min
          MinimumAxiomatization.aux_minimun_rule02[OF Min to_folds f1] z2])
  have backward: "\<turnstile>\<^sub>p ((iter_sepcon (xs @ ys)) \<longrightarrow>\<^sub>p (iter_sepcon xs \<star>\<^sub>p iter_sepcon ys))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min
          MinimumAxiomatization.aux_minimun_rule02[OF Min z1 f2] from_folds])
  show ?thesis by (rule provables_iffp_intros[OF Min Iff forward backward])
qed

lemma provable_iter_sepcon_unfold_right_assoc:
  fixes iffp (infix "<-->" 50)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
    and I: "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
  shows "\<turnstile>\<^sub>p (iter_sepcon xs <--> P.isabelle_fold_right_prodp_no_unit sepcon emp xs)"
proof -
  have M: "ProofTheoryPatternsP.Monotonicity impp provable sepcon"
    by (rule sepcon_Mono[OF S])
  have RU: "ProofTheoryPatternsP.RightUnit impp provable emp sepcon"
    by (rule sepcon_RU[OF E])
  have spec: "\<turnstile>\<^sub>p (iter_sepcon xs <--> foldr sepcon xs emp)"
    by (rule provable_iter_sepcon_spec_right[OF Iff S E I])
  have unfold: "\<turnstile>\<^sub>p (foldr sepcon xs emp <--> P.isabelle_fold_right_prodp_no_unit sepcon emp xs)"
    by (rule P.fold_right_prodp_unfold[where impp=impp and provable=provable
          and iffp=iffp and prodp=sepcon and e=emp and xs=xs, OF Min Iff M RU])
  show ?thesis by (rule P.isabelle_provable_iffp_trans[OF Min Iff spec unfold])
qed

lemma provable_iter_sepcon_unfold_left_assoc:
  fixes iffp (infix "<-->" 50)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
    and I: "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
  shows "\<turnstile>\<^sub>p (iter_sepcon xs <--> (case xs of [] \<Rightarrow> emp | x # ys \<Rightarrow> foldl sepcon x ys))"
proof -
  have M: "ProofTheoryPatternsP.Monotonicity impp provable sepcon"
    by (rule sepcon_Mono[OF S])
  have LU: "ProofTheoryPatternsP.LeftUnit impp provable emp sepcon"
    by (rule sepcon_LU[OF Min S E])
  have spec: "\<turnstile>\<^sub>p (iter_sepcon xs <--> foldl sepcon emp xs)"
    by (rule provable_iter_sepcon_spec_left[OF Iff I])
  have unfold: "\<turnstile>\<^sub>p (foldl sepcon emp xs <--> (case xs of [] \<Rightarrow> emp | x # ys \<Rightarrow> foldl sepcon x ys))"
    by (rule P.fold_left_prodp_unfold[OF Min Iff M LU])
  show ?thesis by (rule P.isabelle_provable_iffp_trans[OF Min Iff spec unfold])
qed

lemma proper_iter_sepcon_impp:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and I: "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
  shows "Proper ((list_all2 (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)))) iter_sepcon"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((iter_sepcon xs) \<longrightarrow>\<^sub>p (iter_sepcon ys))"
    if lists: "list_all2 (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) xs ys" for xs ys
  proof -
    interpret I: IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable by fact
    have M: "ProofTheoryPatternsP.Monotonicity impp provable sepcon"
      by (rule sepcon_Mono[OF S])
    have refl: "\<turnstile>\<^sub>p (emp \<longrightarrow>\<^sub>p emp)" by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
    have folds: "\<turnstile>\<^sub>p ((foldl sepcon emp xs) \<longrightarrow>\<^sub>p (foldl sepcon emp ys))"
      by (rule ProofTheoryPatternsP.fold_left_mono[OF M lists refl])
    have first: "\<turnstile>\<^sub>p ((iter_sepcon xs) \<longrightarrow>\<^sub>p (foldl sepcon emp ys))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min I.provable_iter_sepcon_derives folds])
    show ?thesis
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min first I.provable_derives_iter_sepcon])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare proper_iter_sepcon_impp[proper_rule, separation_rewrite]


lemma proper_iter_sepcon_iffp:
  fixes iffp (infix "<-->" 50)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and I: "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
  shows "Proper ((list_all2 (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y)))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y)))) iter_sepcon"
proof -
  have pointwise: "\<turnstile>\<^sub>p (iter_sepcon xs <--> iter_sepcon ys)"
    if lists: "list_all2 (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) xs ys" for xs ys
  proof -
    have M: "ProofTheoryPatternsP.Monotonicity impp provable sepcon"
      by (rule sepcon_Mono[OF S])
    have refl: "\<turnstile>\<^sub>p (emp <--> emp)" by (rule provable_iffp_refl[OF Min Iff])
    have folds: "\<turnstile>\<^sub>p (foldl sepcon emp xs <--> foldl sepcon emp ys)"
      by (rule P.fold_left_iffp[OF Min Iff M lists refl])
    have sx: "\<turnstile>\<^sub>p (iter_sepcon xs <--> foldl sepcon emp xs)"
      by (rule provable_iter_sepcon_spec_left[OF Iff I])
    have sy: "\<turnstile>\<^sub>p (iter_sepcon ys <--> foldl sepcon emp ys)"
      by (rule provable_iter_sepcon_spec_left[OF Iff I])
    have sy1: "\<turnstile>\<^sub>p ((iter_sepcon ys) \<longrightarrow>\<^sub>p (foldl sepcon emp ys))"
      by (rule provables_iffp_elim1[OF Min Iff sy])
    have sy2: "\<turnstile>\<^sub>p ((foldl sepcon emp ys) \<longrightarrow>\<^sub>p (iter_sepcon ys))"
      by (rule provables_iffp_elim2[OF Min Iff sy])
    have sy_rev: "\<turnstile>\<^sub>p (foldl sepcon emp ys <--> iter_sepcon ys)"
      by (rule provables_iffp_intros[OF Min Iff sy2 sy1])
    have one: "\<turnstile>\<^sub>p (iter_sepcon xs <--> foldl sepcon emp ys)"
      by (rule P.isabelle_provable_iffp_trans[OF Min Iff sx folds])
    show ?thesis by (rule P.isabelle_provable_iffp_trans[OF Min Iff one sy_rev])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare proper_iter_sepcon_iffp[proper_rule, separation_rewrite]


lemma proper_iter_sepcon_Permutation:
  fixes iffp (infix "<-->" 50)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and I: "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
  shows "Proper (Permutation \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y)))) iter_sepcon"
proof -
  have pointwise: "\<turnstile>\<^sub>p (iter_sepcon xs <--> iter_sepcon ys)"
    if perm: "Permutation xs ys" for xs ys
  proof -
    have M: "ProofTheoryPatternsP.Monotonicity impp provable sepcon"
      by (rule sepcon_Mono[OF S])
    have C: "ProofTheoryPatternsP.Commutativity impp provable sepcon"
      by (rule sepcon_Comm[OF S])
    have A: "ProofTheoryPatternsP.Associativity impp provable sepcon"
      by (rule sepcon_Assoc[OF Min S])
    have sx: "\<turnstile>\<^sub>p (iter_sepcon xs <--> foldl sepcon emp xs)"
      by (rule provable_iter_sepcon_spec_left[OF Iff I])
    have folds: "\<turnstile>\<^sub>p (foldl sepcon emp xs <--> foldl sepcon emp ys)"
      by (rule P.assoc_fold_left_Permutation[OF Min Iff M C A perm])
    have sy: "\<turnstile>\<^sub>p (iter_sepcon ys <--> foldl sepcon emp ys)"
      by (rule provable_iter_sepcon_spec_left[OF Iff I])
    have sy_rev: "\<turnstile>\<^sub>p (foldl sepcon emp ys <--> iter_sepcon ys)"
      by (rule P.isabelle_provable_iffp_sym[OF Min Iff sy])
    have one: "\<turnstile>\<^sub>p (iter_sepcon xs <--> foldl sepcon emp ys)"
      by (rule P.isabelle_provable_iffp_trans[OF Min Iff sx folds])
    show ?thesis by (rule P.isabelle_provable_iffp_trans[OF Min Iff one sy_rev])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare proper_iter_sepcon_Permutation[proper_rule, separation_rewrite]


end

context
  fixes derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and emp :: 'e
    and iter_sepcon :: "'e list \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and E: "EmpDeduction sepcon emp derivable1"
    and I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
begin
notation derivable1 (infix "|--" 40)
notation sepcon (infixl "\<star>\<^sub>p" 65)

interpretation B: BasicDeduction derivable1 by fact
interpretation S: SepconDeduction sepcon derivable1 by fact
interpretation I: IterSepconDeduction_left sepcon emp iter_sepcon derivable1 by fact

lemma derivable1_sepcon_iter_sepcon1:
  shows "((iter_sepcon xs) \<star>\<^sub>p (iter_sepcon ys)) |-- (iter_sepcon (xs @ ys))"
proof -
  have M: "ProofTheoryPatternsD1.Monotonicity derivable1 sepcon"
    by (rule derivable1_sepcon_Mono[OF S])
  have A: "ProofTheoryPatternsD1.Associativity derivable1 sepcon"
    by (rule derivable1_sepcon_Assoc[OF B S])
  have LU: "ProofTheoryPatternsD1.LeftUnit derivable1 emp sepcon"
    by (rule derivable1_sepcon_LU[OF B S E])
  have RU: "ProofTheoryPatternsD1.RightUnit derivable1 emp sepcon"
    by (rule derivable1_sepcon_RU[OF E])
  have to_folds: "((iter_sepcon xs) \<star>\<^sub>p (iter_sepcon ys)) |-- ((foldl sepcon emp xs) \<star>\<^sub>p (foldl sepcon emp ys))"
    by (rule S.derivable1_sepcon_mono[OF I.derivable1_iter_sepcon_l
          I.derivable1_iter_sepcon_l])
  have combine: "((foldl sepcon emp xs) \<star>\<^sub>p (foldl sepcon emp ys)) |-- (foldl sepcon emp (xs @ ys))"
    by (rule ProofTheoryPatternsD1.assoc_prodp_fold_left[OF B M A LU RU])
  have one: "((iter_sepcon xs) \<star>\<^sub>p (iter_sepcon ys)) |-- (foldl sepcon emp (xs @ ys))"
    by (rule B.derivable1_trans[OF to_folds combine])
  show ?thesis by (rule B.derivable1_trans[OF one I.derivable1_iter_sepcon_r])
qed

lemma derivable1_sepcon_iter_sepcon2:
  shows "(iter_sepcon (xs @ ys)) |-- ((iter_sepcon xs) \<star>\<^sub>p (iter_sepcon ys))"
proof -
  have M: "ProofTheoryPatternsD1.Monotonicity derivable1 sepcon"
    by (rule derivable1_sepcon_Mono[OF S])
  have A: "ProofTheoryPatternsD1.Associativity derivable1 sepcon"
    by (rule derivable1_sepcon_Assoc[OF B S])
  have LU: "ProofTheoryPatternsD1.LeftUnit derivable1 emp sepcon"
    by (rule derivable1_sepcon_LU[OF B S E])
  have RU: "ProofTheoryPatternsD1.RightUnit derivable1 emp sepcon"
    by (rule derivable1_sepcon_RU[OF E])
  have split: "(foldl sepcon emp (xs @ ys)) |-- ((foldl sepcon emp xs) \<star>\<^sub>p (foldl sepcon emp ys))"
    by (rule ProofTheoryPatternsD1.assoc_fold_left_app[OF B M A LU RU])
  have from_folds: "((foldl sepcon emp xs) \<star>\<^sub>p (foldl sepcon emp ys)) |-- ((iter_sepcon xs) \<star>\<^sub>p (iter_sepcon ys))"
    by (rule S.derivable1_sepcon_mono[OF I.derivable1_iter_sepcon_r
          I.derivable1_iter_sepcon_r])
  have one: "(iter_sepcon (xs @ ys)) |-- ((foldl sepcon emp xs) \<star>\<^sub>p (foldl sepcon emp ys))"
    by (rule B.derivable1_trans[OF I.derivable1_iter_sepcon_l split])
  show ?thesis by (rule B.derivable1_trans[OF one from_folds])
qed

end

locale IterSepconDefinition_left =
  SepconLanguage sepcon + EmpLanguage emp + IterSepconLanguage iter_sepcon
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e and iter_sepcon :: "'e list \<Rightarrow> 'e" +
  assumes iter_sepcon_def_l:
    "\<And>xs. iter_sepcon xs = foldl sepcon emp xs"

locale IterSepconDefinition_right =
  SepconLanguage sepcon + EmpLanguage emp + IterSepconLanguage iter_sepcon
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e and iter_sepcon :: "'e list \<Rightarrow> 'e" +
  assumes iter_sepcon_def_r:
    "\<And>xs. iter_sepcon xs = foldr sepcon xs emp"

context
  fixes sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: "'e"
begin

definition FoldLeftSepcon2IterSepcon :: "'e expr list \<Rightarrow> 'e expr" where
  "FoldLeftSepcon2IterSepcon xs = foldl sepcon emp xs"

definition FoldRightSepcon2IterSepcon :: "'e expr list \<Rightarrow> 'e expr" where
  "FoldRightSepcon2IterSepcon xs = foldr sepcon xs emp"

lemma FoldLeftSepcon2IterSepcon_Normal:
  "IterSepconDefinition_left sepcon emp FoldLeftSepcon2IterSepcon"
  by standard (simp add: FoldLeftSepcon2IterSepcon_def)

lemma FoldRightSepcon2IterSepcon_Normal:
  "IterSepconDefinition_right sepcon emp FoldRightSepcon2IterSepcon"
  by standard (simp add: FoldRightSepcon2IterSepcon_def)

end

context
  fixes impp provable
  assumes Min: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


lemma IterSepconFromDefToAX_L2L:
  assumes D: "IterSepconDefinition_left sepcon emp iter_sepcon"
  shows "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
proof -
  interpret D: IterSepconDefinition_left sepcon emp iter_sepcon by fact
  show ?thesis
  proof
    fix xs
    show "\<turnstile>\<^sub>p ((iter_sepcon xs) \<longrightarrow>\<^sub>p (foldl sepcon emp xs))"
      by (simp add: D.iter_sepcon_def_l MinimumAxiomatization.provable_impp_refl[OF Min])
    show "\<turnstile>\<^sub>p ((foldl sepcon emp xs) \<longrightarrow>\<^sub>p (iter_sepcon xs))"
      by (simp add: D.iter_sepcon_def_l MinimumAxiomatization.provable_impp_refl[OF Min])
  qed
qed

lemma IterSepconFromDefToAX_R2L:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
    and D: "IterSepconDefinition_right sepcon emp iter_sepcon"
  shows "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
proof -
  interpret D: IterSepconDefinition_right sepcon emp iter_sepcon by fact
  have M: "ProofTheoryPatternsP.Monotonicity impp provable sepcon"
    by (rule sepcon_Mono[OF S])
  have A: "ProofTheoryPatternsP.Associativity impp provable sepcon"
    by (rule sepcon_Assoc[OF Min S])
  have LU: "ProofTheoryPatternsP.LeftUnit impp provable emp sepcon"
    by (rule sepcon_LU[OF Min S E])
  have RU: "ProofTheoryPatternsP.RightUnit impp provable emp sepcon"
    by (rule sepcon_RU[OF E])
  show ?thesis
  proof
    fix xs
    show "\<turnstile>\<^sub>p ((iter_sepcon xs) \<longrightarrow>\<^sub>p (foldl sepcon emp xs))"
      unfolding D.iter_sepcon_def_r
      by (rule ProofTheoryPatternsP.assoc_fold_right_fold_left[OF Min M A LU RU])
  next
    fix xs
    show "\<turnstile>\<^sub>p ((foldl sepcon emp xs) \<longrightarrow>\<^sub>p (iter_sepcon xs))"
      unfolding D.iter_sepcon_def_r
      by (rule ProofTheoryPatternsP.assoc_fold_left_fold_right[OF Min M A LU RU])
  qed
qed

end

locale NormalIterWand =
  WandLanguage wand + IterWandLanguage iter_wand
  for wand :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and iter_wand :: "'e list \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes iter_wand_def: "\<And>xs y. iter_wand xs y = foldr wand xs y"

context WandLanguage
begin

definition Wand2IterWand :: "'e expr list \<Rightarrow> 'e expr \<Rightarrow> 'e expr" where
  "Wand2IterWand xs y = foldr wand xs y"

lemma Wand2IterWand_Normal:
  "NormalIterWand wand Wand2IterWand"
  by standard (simp add: Wand2IterWand_def)

end

context
  fixes derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and emp :: 'e
    and iter_sepcon :: "'e list \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
  assumes B: "BasicDeduction derivable1"
    and D: "IterSepconDefinition_left sepcon emp iter_sepcon"
begin
notation derivable1 (infix "|--" 40)

interpretation B: BasicDeduction derivable1 by fact
interpretation D: IterSepconDefinition_left sepcon emp iter_sepcon by fact

lemma IterSepconFromDefToD1_L2L:
  shows "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
proof -
  show ?thesis
  proof
    fix xs
    show "(iter_sepcon xs) |-- (foldl sepcon emp xs)"
      by (simp add: D.iter_sepcon_def_l B.derivable1_refl)
    show "(foldl sepcon emp xs) |-- (iter_sepcon xs)"
      by (simp add: D.iter_sepcon_def_l B.derivable1_refl)
  qed
qed

lemma IterSepconAxiomatization_left2IterSepconDeduction_left:
  shows "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
  by (rule IterSepconFromDefToD1_L2L)

end

method_setup AddConnective_iter_sepcon = \<open>
  Scan.succeed (fn ctxt => SIMPLE_METHOD'
    (FIRST' [resolve_tac ctxt [@{thm IterSepconFromDefToAX_L2L}],
      resolve_tac ctxt [@{thm IterSepconFromDefToAX_R2L}]]))
\<close> "construct iterated separating conjunction from its fold definition"

unbundle no proper_relation_syntax

end
