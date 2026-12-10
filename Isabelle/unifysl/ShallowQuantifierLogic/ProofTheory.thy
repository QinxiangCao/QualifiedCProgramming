theory ProofTheory
  imports
    "../GeneralLogic/ProofTheory/BasicLogicEquiv"
    "../MinimumLogic/ProofTheory/RewriteClass"
    "../PropositionalLogic/ProofTheory/PropositionalRewriteClass"
    "../SeparationLogic/ProofTheory/SeparationRewriteClass"
    "../SeparationLogic/ProofTheory/IterSepcon"
    "../MetaLogicInj/ProofTheory/ProofRules"
    "./ShallowQuantifierSyntax"
begin

text \<open>
  Rocq: Rocq/unifysl/ShallowQuantifierLogic/ProofTheory.v
  Rocq SHA-256: 0256B422B4A6243481652F8AB9538FA59F584A25A4424C0B4B275F25B2BAE76C
  Lean: Lean/unifysl/Unifysl/ShallowQuantifierLogic/ProofTheory.lean
  Lean SHA-256: 4D8E3966D30BE24011E8DF85171431BE547DF54F637A0711F4C0ACFB0714967A
\<close>

locale ShallowExistsDeduction =
  ShallowExistsLanguage exp + Derivable1 derivable1
  for exp :: "('a \<Rightarrow> 'e) \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1s_exp_r:
      "\<And>P Q x. (P |-- Q x) \<Longrightarrow> (P |-- exp Q)"
    and derivable1s_exp_l:
      "\<And>P Q. (\<And>x. (P x |-- Q)) \<Longrightarrow> (exp P |-- Q)"

locale ShallowForallDeduction =
  ShallowForallLanguage allp + Derivable1 derivable1
  for allp :: "('a \<Rightarrow> 'e) \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1s_allp_r:
      "\<And>P Q. (\<And>x. (P |-- Q x)) \<Longrightarrow> (P |-- allp Q)"
    and derivable1s_allp_l:
      "\<And>P Q x. (P x |-- Q) \<Longrightarrow> (allp P |-- Q)"

lemma derivable1s_ex_l_unfold:
  fixes derivable1 (infix "|--" 40)
  assumes F: "ShallowForallDeduction allp derivable1"
    and ex: "\<exists>x. (P x |-- Q)"
  shows "allp P |-- Q"
proof -
  interpret F: ShallowForallDeduction allp derivable1 by fact
  obtain x where "P x |-- Q" using ex by blast
  then show ?thesis by (rule F.derivable1s_allp_l)
qed

context
  fixes derivable1
  assumes B: "BasicDeduction derivable1"
begin
notation derivable1 (infix "|--" 40)

interpretation B: BasicDeduction derivable1 by fact

lemma derivable1_allp_allp_swap:
  assumes FA: "ShallowForallDeduction allpA derivable1"
    and FB: "ShallowForallDeduction allpB derivable1"
  shows "(allpA (\<lambda>x. allpB (\<lambda>y. P x y))) |-- (allpB (\<lambda>y. allpA (\<lambda>x. P x y)))"
proof -
  interpret FA: ShallowForallDeduction allpA derivable1 by fact
  interpret FB: ShallowForallDeduction allpB derivable1 by fact
  show ?thesis
  proof (rule FB.derivable1s_allp_r)
    fix y
    show "(allpA (\<lambda>x. allpB (\<lambda>y. P x y))) |-- (allpA (\<lambda>x. P x y))"
    proof (rule FA.derivable1s_allp_r)
      fix x
      have "(allpB (\<lambda>y. P x y)) |-- (P x y)"
        by (rule FB.derivable1s_allp_l, rule B.derivable1_refl)
      then show "(allpA (\<lambda>x. allpB (\<lambda>y. P x y))) |-- (P x y)"
        by (rule FA.derivable1s_allp_l)
    qed
  qed
qed

lemma derivable1_exp_allp_swap:
  assumes E: "ShallowExistsDeduction expA derivable1"
    and FA: "ShallowForallDeduction allpA derivable1"
    and FB: "ShallowForallDeduction allpB derivable1"
  shows "(expA (\<lambda>x. allpB (\<lambda>y. P x y))) |-- (allpB (\<lambda>y. expA (\<lambda>x. P x y)))"
proof -
  interpret E: ShallowExistsDeduction expA derivable1 by fact
  interpret FB: ShallowForallDeduction allpB derivable1 by fact
  show ?thesis
  proof (rule E.derivable1s_exp_l)
    fix x
    show "(allpB (\<lambda>y. P x y)) |-- (allpB (\<lambda>y. expA (\<lambda>x. P x y)))"
    proof (rule FB.derivable1s_allp_r)
      fix y
      have "(P x y) |-- (expA (\<lambda>x. P x y))"
        by (rule E.derivable1s_exp_r, rule B.derivable1_refl)
      then show "(allpB (\<lambda>y. P x y)) |-- (expA (\<lambda>x. P x y))"
        by (rule FB.derivable1s_allp_l)
    qed
  qed
qed

lemma aux_ex_and0:
  fixes andp (infixl "&&" 65)
  assumes A: "AndDeduction andp derivable1"
    and E: "ShallowExistsDeduction exp derivable1"
  shows "(exp (\<lambda>a. (P a && Q a))) |-- (exp P && exp Q)"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret E: ShallowExistsDeduction exp derivable1 by fact
  show ?thesis
  proof (rule A.derivable1s_truep_intros)
    show "(exp (\<lambda>a. (P a && Q a))) |-- (exp P)"
    proof (rule E.derivable1s_exp_l)
      fix a
      have "(P a && Q a) |-- (P a)"
        by (rule A.derivable1_andp_elim1)
      moreover have "(P a) |-- (exp P)"
        by (rule E.derivable1s_exp_r, rule B.derivable1_refl)
      ultimately show "(P a && Q a) |-- (exp P)"
        by (rule B.derivable1_trans)
    qed
    show "(exp (\<lambda>a. (P a && Q a))) |-- (exp Q)"
    proof (rule E.derivable1s_exp_l)
      fix a
      have "(P a && Q a) |-- (Q a)"
        by (rule A.derivable1_andp_elim2)
      moreover have "(Q a) |-- (exp Q)"
        by (rule E.derivable1s_exp_r, rule B.derivable1_refl)
      ultimately show "(P a && Q a) |-- (exp Q)"
        by (rule B.derivable1_trans)
    qed
  qed
qed

lemma aux_ex_and1':
  fixes andp (infixl "&&" 65)
  assumes A: "AndDeduction andp derivable1"
    and E: "ShallowExistsDeduction exp derivable1"
  shows "(exp (\<lambda>x. (P x && Q))) |-- (exp P && Q)"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret E: ShallowExistsDeduction exp derivable1 by fact
  show ?thesis
  proof (rule A.derivable1s_truep_intros)
    show "(exp (\<lambda>x. (P x && Q))) |-- (exp P)"
    proof (rule E.derivable1s_exp_l)
      fix x
      show "(P x && Q) |-- (exp P)"
        by (rule B.derivable1_trans[OF A.derivable1_andp_elim1],
            rule E.derivable1s_exp_r, rule B.derivable1_refl)
    qed
    show "(exp (\<lambda>x. (P x && Q))) |-- Q"
      by (rule E.derivable1s_exp_l, rule A.derivable1_andp_elim2)
  qed
qed

lemma aux_ex_and2':
  fixes andp (infixl "&&" 65)
  assumes A: "AndDeduction andp derivable1"
    and E: "ShallowExistsDeduction exp derivable1"
  shows "(exp (\<lambda>x. (P && Q x))) |-- (P && exp Q)"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret E: ShallowExistsDeduction exp derivable1 by fact
  show ?thesis
  proof (rule A.derivable1s_truep_intros)
    show "(exp (\<lambda>x. (P && Q x))) |-- P"
      by (rule E.derivable1s_exp_l, rule A.derivable1_andp_elim1)
    show "(exp (\<lambda>x. (P && Q x))) |-- (exp Q)"
    proof (rule E.derivable1s_exp_l)
      fix x
      show "(P && Q x) |-- (exp Q)"
        by (rule B.derivable1_trans[OF A.derivable1_andp_elim2],
            rule E.derivable1s_exp_r, rule B.derivable1_refl)
    qed
  qed
qed

lemma aux_ex_and1_:
  fixes andp (infixl "&&" 65)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
  assumes A: "AndDeduction andp derivable1"
    and E: "ShallowExistsDeduction exp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
  shows "(exp P && Q) |-- (exp (\<lambda>x. (P x && Q)))"
proof -
  interpret E: ShallowExistsDeduction exp derivable1 by fact
  interpret Adj: ImpAndAdjointDeduction impp andp derivable1 by fact
  have inner: "(exp P) |-- (Q \<longrightarrow>\<^sub>p exp (\<lambda>x. (P x && Q)))"
  proof (rule E.derivable1s_exp_l)
    fix x
    have "(P x && Q) |-- (exp (\<lambda>x. (P x && Q)))"
      by (rule E.derivable1s_exp_r, rule B.derivable1_refl)
    then show "(P x) |-- (Q \<longrightarrow>\<^sub>p exp (\<lambda>x. (P x && Q)))"
      using Adj.derivable1s_impp_andp_adjoint by blast
  qed
  show ?thesis using Adj.derivable1s_impp_andp_adjoint inner by blast
qed

lemma aux_ex_and2_:
  fixes andp (infixl "&&" 65)
  assumes A: "AndDeduction andp derivable1"
    and E: "ShallowExistsDeduction exp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
  shows "(P && exp Q) |-- (exp (\<lambda>x. (P && Q x)))"
proof -
  have comm1: "(P && exp Q) |-- (exp Q && P)"
    by (rule derivable1_andp_comm[OF A])
  have main: "(exp Q && P) |-- (exp (\<lambda>x. (Q x && P)))"
    by (rule aux_ex_and1_[OF A E Adj])
  have point:
    "(exp (\<lambda>x. (Q x && P))) |-- (exp (\<lambda>x. (P && Q x)))"
  proof -
    interpret E: ShallowExistsDeduction exp derivable1 by fact
    show ?thesis
    proof (rule E.derivable1s_exp_l)
      fix x
      have "(Q x && P) |-- (P && Q x)"
        by (rule derivable1_andp_comm[OF A])
      moreover have "(P && Q x) |-- (exp (\<lambda>x. (P && Q x)))"
        by (rule E.derivable1s_exp_r, rule B.derivable1_refl)
      ultimately show "(Q x && P) |-- (exp (\<lambda>x. (P && Q x)))"
        by (rule B.derivable1_trans)
    qed
  qed
  show ?thesis by (rule B.derivable1_trans[OF comm1],
      rule B.derivable1_trans[OF main point])
qed

end

locale deduction_exp_and =
  ShallowExistsLanguage exp + AndLanguage andp + Derivable1 derivable1
  for exp :: "('a \<Rightarrow> 'e) \<Rightarrow> 'e"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_exp_andp_l:
      "\<And>P Q. ((exp P && Q) |-- exp (\<lambda>x. (P x && Q)))"
    and derivable1_andp_exp_l:
      "\<And>P Q. ((P && exp Q) |-- exp (\<lambda>x. (P && Q x)))"

context
  fixes derivable1
  assumes B: "BasicDeduction derivable1"
begin
notation derivable1 (infix "|--" 40)

interpretation B: BasicDeduction derivable1 by fact

lemma ExpDeduction2ExsitsAnd:
  assumes A: "AndDeduction andp derivable1"
    and E: "ShallowExistsDeduction exp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
  shows "deduction_exp_and exp andp derivable1"
  by standard (rule aux_ex_and1_[OF B A E Adj], rule aux_ex_and2_[OF B A E Adj])

lemma logic_equiv_exp_andp:
  fixes andp (infixl "&&" 65)
    and logic_equiv (infix "--||--" 39)
  assumes A: "AndDeduction andp derivable1"
    and E: "ShallowExistsDeduction exp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
    and ED: "EquivDerivable1 derivable1 logic_equiv"
  shows "(exp P && Q) --||-- exp (\<lambda>x. (P x && Q))"
proof -
  interpret ED: EquivDerivable1 derivable1 logic_equiv by fact
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF aux_ex_and1_[OF B A E Adj] aux_ex_and1'[OF B A E]])
qed

lemma isabelle_derivable1_exp_sepcon_l:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
    and wand (infixr "-\<star>\<^sub>p" 55)
  assumes E: "ShallowExistsDeduction exp derivable1"
    and W: "WandDeduction sepcon wand derivable1"
    and S: "SepconDeduction sepcon derivable1"
  shows "(exp P \<star>\<^sub>p Q) |-- (exp (\<lambda>x. (P x \<star>\<^sub>p Q)))"
proof -
  interpret E: ShallowExistsDeduction exp derivable1 by fact
  interpret W: WandDeduction sepcon wand derivable1 by fact
  have inner: "(exp P) |-- (Q -\<star>\<^sub>p exp (\<lambda>x. (P x \<star>\<^sub>p Q)))"
  proof (rule E.derivable1s_exp_l)
    fix x
    have "(P x \<star>\<^sub>p Q) |-- (exp (\<lambda>x. (P x \<star>\<^sub>p Q)))"
      by (rule E.derivable1s_exp_r, rule B.derivable1_refl)
    then show "(P x) |-- (Q -\<star>\<^sub>p exp (\<lambda>x. (P x \<star>\<^sub>p Q)))"
      using W.derivable1s_wand_sepcon_adjoint by blast
  qed
  show ?thesis using W.derivable1s_wand_sepcon_adjoint inner by blast
qed

end

lemma "__derivable1_exp_sepcon_l":
  fixes derivable1 (infix "|--" 40)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes B: "BasicDeduction derivable1"
    and E: "ShallowExistsDeduction exp derivable1"
    and W: "WandDeduction sepcon wand derivable1"
    and S: "SepconDeduction sepcon derivable1"
  shows "(exp P \<star>\<^sub>p Q) |-- exp (\<lambda>x. (P x \<star>\<^sub>p Q))"
  by (rule isabelle_derivable1_exp_sepcon_l[OF B E W S])

lemma isabelle_derivable1_sepcon_exp_l:
  fixes derivable1 (infix "|--" 40)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes B: "BasicDeduction derivable1"
    and E: "ShallowExistsDeduction exp derivable1"
    and W: "WandDeduction sepcon wand derivable1"
    and S: "SepconDeduction sepcon derivable1"
  shows "(P \<star>\<^sub>p exp Q) |-- exp (\<lambda>x. (P \<star>\<^sub>p Q x))"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret E: ShallowExistsDeduction exp derivable1 by fact
  have comm: "(P \<star>\<^sub>p exp Q) |-- (exp Q \<star>\<^sub>p P)"
    by (rule SepconDeduction.derivable1_sepcon_comm[OF S])
  have main: "(exp Q \<star>\<^sub>p P) |-- exp (\<lambda>x. (Q x \<star>\<^sub>p P))"
    by (rule isabelle_derivable1_exp_sepcon_l[OF B E W S])
  have point: "exp (\<lambda>x. (Q x \<star>\<^sub>p P)) |-- exp (\<lambda>x. (P \<star>\<^sub>p Q x))"
  proof (rule E.derivable1s_exp_l)
    fix x
    have "(Q x \<star>\<^sub>p P) |-- (P \<star>\<^sub>p Q x)"
      by (rule SepconDeduction.derivable1_sepcon_comm[OF S])
    moreover have "(P \<star>\<^sub>p Q x) |-- exp (\<lambda>x. (P \<star>\<^sub>p Q x))"
      by (rule E.derivable1s_exp_r, rule B.derivable1_refl)
    ultimately show "(Q x \<star>\<^sub>p P) |-- exp (\<lambda>x. (P \<star>\<^sub>p Q x))"
      by (rule B.derivable1_trans)
  qed
  show ?thesis by (rule B.derivable1_trans[OF comm],
      rule B.derivable1_trans[OF main point])
qed

lemma "__derivable1_sepcon_exp_l":
  fixes derivable1 (infix "|--" 40)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes B: "BasicDeduction derivable1"
    and E: "ShallowExistsDeduction exp derivable1"
    and W: "WandDeduction sepcon wand derivable1"
    and S: "SepconDeduction sepcon derivable1"
  shows "(P \<star>\<^sub>p exp Q) |-- exp (\<lambda>x. (P \<star>\<^sub>p Q x))"
  by (rule isabelle_derivable1_sepcon_exp_l[OF B E W S])

locale deduction_exp_sepcon =
  ShallowExistsLanguage exp + SepconLanguage sepcon + Derivable1 derivable1
  for exp :: "('a \<Rightarrow> 'e) \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_exp_sepcon_l:
      "\<And>P Q. ((exp P \<star>\<^sub>p Q) |-- exp (\<lambda>x. (P x \<star>\<^sub>p Q)))"
    and derivable1_sepcon_exp_l:
      "\<And>P Q. ((P \<star>\<^sub>p exp Q) |-- exp (\<lambda>x. (P \<star>\<^sub>p Q x)))"

context
  fixes derivable1 exp sepcon wand
  assumes B: "BasicDeduction derivable1"
    and E: "ShallowExistsDeduction exp derivable1"
    and W: "WandDeduction sepcon wand derivable1"
    and S: "SepconDeduction sepcon derivable1"
begin
notation derivable1 (infix "|--" 40)
notation sepcon (infixl "\<star>\<^sub>p" 65)

interpretation B: BasicDeduction derivable1 by fact
interpretation E: ShallowExistsDeduction exp derivable1 by fact

lemma ExpDeduction2ExsitsSepcon:
  shows "deduction_exp_sepcon exp sepcon derivable1"
proof
  show "\<And>P Q. (((exp P) \<star>\<^sub>p Q) |-- (exp (\<lambda>x. ((P x) \<star>\<^sub>p Q))))"
    by (rule isabelle_derivable1_exp_sepcon_l[OF B E W S])
  show "\<And>P Q. ((P \<star>\<^sub>p (exp Q)) |-- (exp (\<lambda>x. (P \<star>\<^sub>p (Q x)))))"
    by (rule isabelle_derivable1_sepcon_exp_l[OF B E W S])
qed

lemma logic_equiv_exp_sepcon:
  fixes logic_equiv (infix "--||--" 39)
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
  shows "((exp P) \<star>\<^sub>p Q) --||-- exp (\<lambda>x. ((P x) \<star>\<^sub>p Q))"
proof -
  interpret ED: EquivDerivable1 derivable1 logic_equiv by fact
  have backward: "(exp (\<lambda>x. ((P x) \<star>\<^sub>p Q))) |-- ((exp P) \<star>\<^sub>p Q)"
  proof (rule E.derivable1s_exp_l)
    fix x
    have left: "(P x) |-- (exp P)"
      by (rule E.derivable1s_exp_r, rule B.derivable1_refl)
    show "((P x) \<star>\<^sub>p Q) |-- ((exp P) \<star>\<^sub>p Q)"
      by (rule SepconDeduction.derivable1_sepcon_mono[OF S left B.derivable1_refl])
  qed
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF isabelle_derivable1_exp_sepcon_l[OF B E W S] backward])
qed

end

lemma fold_left_prop:
  assumes assoc: "\<And>x y z. f (f x y) z = f x (f y z)"
  shows "foldl f (f a b) l = f a (foldl f b l)"
  using assms
proof (induction l arbitrary: a b)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have "foldl f (f (f a b) x) xs = foldl f (f a (f b x)) xs"
    by (simp only: Cons.prems)
  also have "... = f a (foldl f (f b x) xs)"
    by (rule Cons.IH[OF Cons.prems])
  finally show ?case by simp
qed

lemma fold_left_sepcon_cong:
  fixes derivable1 (infix "|--" 40)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and ab: "a |-- b"
  shows "foldl sepcon a l |-- foldl sepcon b l"
  using ab
proof (induction l arbitrary: a b)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  interpret B: BasicDeduction derivable1 by fact
  have step: "(a \<star>\<^sub>p x) |-- (b \<star>\<^sub>p x)"
    by (rule SepconDeduction.derivable1_sepcon_mono[OF S Cons.prems B.derivable1_refl])
  show ?case by (simp only: foldl_Cons, rule Cons.IH[OF step])
qed

lemmas derivable1_sepcon_assoc2 = SeparationLogic.derivable1_sepcon_assoc2

context
  fixes derivable1 sepcon
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
begin
notation derivable1 (infix "|--" 40)
notation sepcon (infixl "\<star>\<^sub>p" 65)

interpretation B: BasicDeduction derivable1 by fact
interpretation S: SepconDeduction sepcon derivable1 by fact

lemma fold_left_prop_sepcon1:
  shows "(foldl sepcon (a \<star>\<^sub>p b) l) |-- (a \<star>\<^sub>p (foldl sepcon b l))"
proof (induction l arbitrary: a b)
  case Nil
  show ?case by (simp add: B.derivable1_refl)
next
  case (Cons x xs)
  have first: "(foldl sepcon ((a \<star>\<^sub>p b) \<star>\<^sub>p x) xs) |-- (foldl sepcon (a \<star>\<^sub>p (b \<star>\<^sub>p x)) xs)"
    by (rule fold_left_sepcon_cong[OF B S derivable1_sepcon_assoc2[OF B S]])
  have second: "(foldl sepcon (a \<star>\<^sub>p (b \<star>\<^sub>p x)) xs) |-- (a \<star>\<^sub>p (foldl sepcon (b \<star>\<^sub>p x) xs))"
    by (rule Cons.IH)
  show ?case by (simp only: foldl_Cons, rule B.derivable1_trans[OF first second])
qed

lemma fold_left_prop_sepcon2:
  shows "(a \<star>\<^sub>p (foldl sepcon b l)) |-- (foldl sepcon (a \<star>\<^sub>p b) l)"
proof (induction l arbitrary: a b)
  case Nil
  show ?case by (simp add: B.derivable1_refl)
next
  case (Cons x xs)
  have first: "(a \<star>\<^sub>p (foldl sepcon (b \<star>\<^sub>p x) xs)) |-- (foldl sepcon (a \<star>\<^sub>p (b \<star>\<^sub>p x)) xs)"
    by (rule Cons.IH)
  have second: "(foldl sepcon (a \<star>\<^sub>p (b \<star>\<^sub>p x)) xs) |-- (foldl sepcon ((a \<star>\<^sub>p b) \<star>\<^sub>p x) xs)"
    by (rule fold_left_sepcon_cong[OF B S SepconDeduction.derivable1_sepcon_assoc1[OF S]])
  show ?case by (simp only: foldl_Cons, rule B.derivable1_trans[OF first second])
qed

lemma itersepcon_cons:
  assumes I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
  shows "((iter_sepcon (a # l)) |-- (a \<star>\<^sub>p (iter_sepcon l))) \<and>
    ((a \<star>\<^sub>p (iter_sepcon l)) |-- (iter_sepcon (a # l)))"
proof -
  interpret I: IterSepconDeduction_left sepcon emp iter_sepcon derivable1 by fact
  have fold_comm_fwd:
    "(foldl sepcon (emp \<star>\<^sub>p a) l) |-- (foldl sepcon (a \<star>\<^sub>p emp) l)"
    by (rule fold_left_sepcon_cong[OF B S S.derivable1_sepcon_comm])
  have fold_comm_bwd:
    "(foldl sepcon (a \<star>\<^sub>p emp) l) |-- (foldl sepcon (emp \<star>\<^sub>p a) l)"
    by (rule fold_left_sepcon_cong[OF B S S.derivable1_sepcon_comm])
  have tail_fwd: "(a \<star>\<^sub>p (foldl sepcon emp l)) |-- (a \<star>\<^sub>p (iter_sepcon l))"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl I.derivable1_iter_sepcon_r])
  have tail_bwd: "(a \<star>\<^sub>p (iter_sepcon l)) |-- (a \<star>\<^sub>p (foldl sepcon emp l))"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl I.derivable1_iter_sepcon_l])
  have fwd: "(iter_sepcon (a # l)) |-- (a \<star>\<^sub>p (iter_sepcon l))"
  proof -
    have one: "(iter_sepcon (a # l)) |-- (foldl sepcon (emp \<star>\<^sub>p a) l)"
      using I.derivable1_iter_sepcon_l[of "a # l"] by simp
    have three: "(foldl sepcon (a \<star>\<^sub>p emp) l) |-- (a \<star>\<^sub>p (foldl sepcon emp l))"
      by (rule fold_left_prop_sepcon1)
    show ?thesis
      by (rule B.derivable1_trans[OF one],
          rule B.derivable1_trans[OF fold_comm_fwd],
          rule B.derivable1_trans[OF three tail_fwd])
  qed
  have bwd: "(a \<star>\<^sub>p (iter_sepcon l)) |-- (iter_sepcon (a # l))"
  proof -
    have two: "(a \<star>\<^sub>p (foldl sepcon emp l)) |-- (foldl sepcon (a \<star>\<^sub>p emp) l)"
      by (rule fold_left_prop_sepcon2)
    have four: "(foldl sepcon (emp \<star>\<^sub>p a) l) |-- (iter_sepcon (a # l))"
      using I.derivable1_iter_sepcon_r[of "a # l"] by simp
    show ?thesis
      by (rule B.derivable1_trans[OF tail_bwd],
          rule B.derivable1_trans[OF two],
          rule B.derivable1_trans[OF fold_comm_bwd four])
  qed
  show ?thesis by (rule conjI[OF fwd bwd])
qed

lemma itersepcon_cons1:
  assumes I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
  shows "(iter_sepcon (a # l)) |-- (a \<star>\<^sub>p (iter_sepcon l))"
  by (rule conjunct1[OF itersepcon_cons[OF I]])

lemma itersepcon_cons2:
  assumes I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
  shows "(a \<star>\<^sub>p (iter_sepcon l)) |-- (iter_sepcon (a # l))"
  by (rule conjunct2[OF itersepcon_cons[OF I]])

lemma itersepcon_app:
  assumes E: "EmpDeduction sepcon emp derivable1"
    and I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
  shows "(((iter_sepcon l1) \<star>\<^sub>p (iter_sepcon l2)) |-- (iter_sepcon (l1 @ l2))) \<and>
    ((iter_sepcon (l1 @ l2)) |-- ((iter_sepcon l1) \<star>\<^sub>p (iter_sepcon l2)))"
proof (induction l1)
  case Nil
  interpret E: EmpDeduction sepcon emp derivable1 by fact
  interpret I: IterSepconDeduction_left sepcon emp iter_sepcon derivable1 by fact
  have f1: "((iter_sepcon []) \<star>\<^sub>p (iter_sepcon l2)) |-- (emp \<star>\<^sub>p (iter_sepcon l2))"
    by (rule S.derivable1_sepcon_mono[OF _ B.derivable1_refl],
        use I.derivable1_iter_sepcon_l[of "[]"] in simp)
  have f2: "(emp \<star>\<^sub>p (iter_sepcon l2)) |-- ((iter_sepcon l2) \<star>\<^sub>p emp)" by (rule S.derivable1_sepcon_comm)
  have fwd: "((iter_sepcon []) \<star>\<^sub>p (iter_sepcon l2)) |-- (iter_sepcon ([] @ l2))"
    by (simp only: append_Nil,
        rule B.derivable1_trans[OF f1],
        rule B.derivable1_trans[OF f2 E.derivable1_sepcon_emp_l])
  have b1: "(iter_sepcon l2) |-- ((iter_sepcon l2) \<star>\<^sub>p emp)"
    by (rule E.derivable1_sepcon_emp_r)
  have b2: "((iter_sepcon l2) \<star>\<^sub>p emp) |-- (emp \<star>\<^sub>p (iter_sepcon l2))" by (rule S.derivable1_sepcon_comm)
  have b3: "(emp \<star>\<^sub>p (iter_sepcon l2)) |-- ((iter_sepcon []) \<star>\<^sub>p (iter_sepcon l2))"
    by (rule S.derivable1_sepcon_mono[OF _ B.derivable1_refl],
        use I.derivable1_iter_sepcon_r[of "[]"] in simp)
  have bwd: "(iter_sepcon ([] @ l2)) |-- ((iter_sepcon []) \<star>\<^sub>p (iter_sepcon l2))"
    by (simp only: append_Nil,
        rule B.derivable1_trans[OF b1],
        rule B.derivable1_trans[OF b2 b3])
  show ?case by (rule conjI[OF fwd bwd])
next
  case (Cons a l1)
  have ih1: "((iter_sepcon l1) \<star>\<^sub>p (iter_sepcon l2)) |-- (iter_sepcon (l1 @ l2))" by (rule conjunct1[OF Cons.IH])
  have ih2: "(iter_sepcon (l1 @ l2)) |-- ((iter_sepcon l1) \<star>\<^sub>p (iter_sepcon l2))" by (rule conjunct2[OF Cons.IH])
  have fwd:
    "((iter_sepcon (a # l1)) \<star>\<^sub>p (iter_sepcon l2)) |-- (iter_sepcon ((a # l1) @ l2))"
  proof -
    have h1: "((iter_sepcon (a # l1)) \<star>\<^sub>p (iter_sepcon l2)) |-- ((a \<star>\<^sub>p (iter_sepcon l1)) \<star>\<^sub>p (iter_sepcon l2))"
      by (rule S.derivable1_sepcon_mono[OF itersepcon_cons1[OF I]
          B.derivable1_refl])
    have h2: "((a \<star>\<^sub>p (iter_sepcon l1)) \<star>\<^sub>p (iter_sepcon l2)) |-- (a \<star>\<^sub>p ((iter_sepcon l1) \<star>\<^sub>p (iter_sepcon l2)))"
      by (rule derivable1_sepcon_assoc2[OF B S])
    have h3: "(a \<star>\<^sub>p ((iter_sepcon l1) \<star>\<^sub>p (iter_sepcon l2))) |-- (a \<star>\<^sub>p (iter_sepcon (l1 @ l2)))"
      by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl ih1])
    have h4: "(a \<star>\<^sub>p (iter_sepcon (l1 @ l2))) |-- (iter_sepcon (a # (l1 @ l2)))"
      by (rule itersepcon_cons2[OF I])
    show ?thesis by (simp only: append_Cons,
        rule B.derivable1_trans[OF h1], rule B.derivable1_trans[OF h2],
        rule B.derivable1_trans[OF h3 h4])
  qed
  have bwd:
    "(iter_sepcon ((a # l1) @ l2)) |-- ((iter_sepcon (a # l1)) \<star>\<^sub>p (iter_sepcon l2))"
  proof -
    have h1: "(iter_sepcon (a # (l1 @ l2))) |-- (a \<star>\<^sub>p (iter_sepcon (l1 @ l2)))"
      by (rule itersepcon_cons1[OF I])
    have h2: "(a \<star>\<^sub>p (iter_sepcon (l1 @ l2))) |-- (a \<star>\<^sub>p ((iter_sepcon l1) \<star>\<^sub>p (iter_sepcon l2)))"
      by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl ih2])
    have h3: "(a \<star>\<^sub>p ((iter_sepcon l1) \<star>\<^sub>p (iter_sepcon l2))) |-- ((a \<star>\<^sub>p (iter_sepcon l1)) \<star>\<^sub>p (iter_sepcon l2))"
      by (rule S.derivable1_sepcon_assoc1)
    have h4: "((a \<star>\<^sub>p (iter_sepcon l1)) \<star>\<^sub>p (iter_sepcon l2)) |-- ((iter_sepcon (a # l1)) \<star>\<^sub>p (iter_sepcon l2))"
      by (rule S.derivable1_sepcon_mono[OF itersepcon_cons2[OF I]
          B.derivable1_refl])
    show ?thesis by (simp only: append_Cons,
        rule B.derivable1_trans[OF h1], rule B.derivable1_trans[OF h2],
        rule B.derivable1_trans[OF h3 h4])
  qed
  show ?case by (rule conjI[OF fwd bwd])
qed

lemma itersepcon_app1:
  assumes E: "EmpDeduction sepcon emp derivable1"
    and I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
  shows "((iter_sepcon l1) \<star>\<^sub>p (iter_sepcon l2)) |-- (iter_sepcon (l1 @ l2))"
  by (rule conjunct1[OF itersepcon_app[OF E I]])

lemma itersepcon_app2:
  assumes E: "EmpDeduction sepcon emp derivable1"
    and I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
  shows "(iter_sepcon (l1 @ l2)) |-- ((iter_sepcon l1) \<star>\<^sub>p (iter_sepcon l2))"
  by (rule conjunct2[OF itersepcon_app[OF E I]])

lemma itersepcon_flatten_:
  assumes E: "EmpDeduction sepcon emp derivable1"
    and I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
  shows "(iter_sepcon (xs1 @ (iter_sepcon xs2 # xs3))) |-- (iter_sepcon (xs1 @ xs2 @ xs3))"
proof (induction xs1)
  case Nil
  have one: "(iter_sepcon (iter_sepcon xs2 # xs3)) |-- ((iter_sepcon xs2) \<star>\<^sub>p (iter_sepcon xs3))"
    by (rule itersepcon_cons1[OF I])
  have two: "((iter_sepcon xs2) \<star>\<^sub>p (iter_sepcon xs3)) |-- (iter_sepcon (xs2 @ xs3))"
    by (rule itersepcon_app1[OF E I])
  show ?case by (simp only: append_Nil, rule B.derivable1_trans[OF one two])
next
  case (Cons a xs1)
  have one: "(iter_sepcon (a # (xs1 @ (iter_sepcon xs2 # xs3)))) |-- (a \<star>\<^sub>p (iter_sepcon (xs1 @ (iter_sepcon xs2 # xs3))))"
    by (rule itersepcon_cons1[OF I])
  have two: "(a \<star>\<^sub>p (iter_sepcon (xs1 @ (iter_sepcon xs2 # xs3)))) |-- (a \<star>\<^sub>p (iter_sepcon (xs1 @ xs2 @ xs3)))"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl Cons.IH])
  have three: "(a \<star>\<^sub>p (iter_sepcon (xs1 @ xs2 @ xs3))) |-- (iter_sepcon (a # (xs1 @ xs2 @ xs3)))"
    by (rule itersepcon_cons2[OF I])
  show ?case by (simp only: append_Cons,
      rule B.derivable1_trans[OF one], rule B.derivable1_trans[OF two three])
qed

end

locale IterSepconFlatten =
  IterSepconLanguage iter_sepcon + Derivable1 derivable1
  for iter_sepcon :: "'e list \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_iter_sepcon_flatten:
    "\<And>xs1 xs2 xs3. (iter_sepcon (xs1 @ (iter_sepcon xs2 # xs3)) |-- iter_sepcon (xs1 @ xs2 @ xs3))"

context
  fixes derivable1 sepcon
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
begin
notation derivable1 (infix "|--" 40)
notation sepcon (infixl "\<star>\<^sub>p" 65)

interpretation B: BasicDeduction derivable1 by fact
interpretation S: SepconDeduction sepcon derivable1 by fact

lemma DeductionSepconFlatten:
  assumes E: "EmpDeduction sepcon emp derivable1"
    and I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
  shows "IterSepconFlatten iter_sepcon derivable1"
  by standard (rule itersepcon_flatten_[OF B S E I])

lemma itersepcon_ex:
  assumes E: "EmpDeduction sepcon emp derivable1"
    and I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
    and Ex: "ShallowExistsDeduction exp derivable1"
    and ES: "deduction_exp_sepcon exp sepcon derivable1"
  shows "(iter_sepcon (xs1 @ (exp x # xs3))) |-- (exp (\<lambda>a. iter_sepcon (xs1 @ (x a # xs3))))"
proof -
  interpret Ex: ShallowExistsDeduction exp derivable1 by fact
  interpret ES: deduction_exp_sepcon exp sepcon derivable1 by fact
  have h1: "(iter_sepcon (xs1 @ (exp x # xs3))) |-- ((iter_sepcon xs1) \<star>\<^sub>p (iter_sepcon (exp x # xs3)))"
    by (rule itersepcon_app2[OF B S E I])
  have h2: "((iter_sepcon xs1) \<star>\<^sub>p (iter_sepcon (exp x # xs3))) |-- ((iter_sepcon xs1) \<star>\<^sub>p ((exp x) \<star>\<^sub>p (iter_sepcon xs3)))"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl
        itersepcon_cons1[OF B S I]])
  have h3: "((iter_sepcon xs1) \<star>\<^sub>p ((exp x) \<star>\<^sub>p (iter_sepcon xs3))) |-- (((iter_sepcon xs1) \<star>\<^sub>p (exp x)) \<star>\<^sub>p (iter_sepcon xs3))"
    by (rule S.derivable1_sepcon_assoc1)
  have h4: "(((iter_sepcon xs1) \<star>\<^sub>p (exp x)) \<star>\<^sub>p (iter_sepcon xs3)) |-- ((exp (\<lambda>a. ((iter_sepcon xs1) \<star>\<^sub>p (x a)))) \<star>\<^sub>p (iter_sepcon xs3))"
    by (rule S.derivable1_sepcon_mono[OF ES.derivable1_sepcon_exp_l
        B.derivable1_refl])
  have h5: "((exp (\<lambda>a. ((iter_sepcon xs1) \<star>\<^sub>p (x a)))) \<star>\<^sub>p (iter_sepcon xs3)) |-- (exp (\<lambda>a. (((iter_sepcon xs1) \<star>\<^sub>p (x a)) \<star>\<^sub>p (iter_sepcon xs3))))"
    by (rule ES.derivable1_exp_sepcon_l)
  have h6: "(exp (\<lambda>a. (((iter_sepcon xs1) \<star>\<^sub>p (x a)) \<star>\<^sub>p (iter_sepcon xs3)))) |-- (exp (\<lambda>a. iter_sepcon (xs1 @ (x a # xs3))))"
  proof (rule Ex.derivable1s_exp_l)
    fix a
    have p1: "(((iter_sepcon xs1) \<star>\<^sub>p (x a)) \<star>\<^sub>p (iter_sepcon xs3)) |-- ((iter_sepcon xs1) \<star>\<^sub>p ((x a) \<star>\<^sub>p (iter_sepcon xs3)))"
      by (rule derivable1_sepcon_assoc2[OF B S])
    have p2: "((iter_sepcon xs1) \<star>\<^sub>p ((x a) \<star>\<^sub>p (iter_sepcon xs3))) |-- ((iter_sepcon xs1) \<star>\<^sub>p (iter_sepcon (x a # xs3)))"
      by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl
          itersepcon_cons2[OF B S I]])
    have p3: "((iter_sepcon xs1) \<star>\<^sub>p (iter_sepcon (x a # xs3))) |-- (iter_sepcon (xs1 @ (x a # xs3)))"
      by (rule itersepcon_app1[OF B S E I])
    have branch: "(((iter_sepcon xs1) \<star>\<^sub>p (x a)) \<star>\<^sub>p (iter_sepcon xs3)) |-- (iter_sepcon (xs1 @ (x a # xs3)))"
      by (rule B.derivable1_trans[OF p1],
          rule B.derivable1_trans[OF p2 p3])
    show "(((iter_sepcon xs1) \<star>\<^sub>p (x a)) \<star>\<^sub>p (iter_sepcon xs3)) |-- (exp (\<lambda>a. iter_sepcon (xs1 @ (x a # xs3))))"
      by (rule B.derivable1_trans[OF branch],
          rule Ex.derivable1s_exp_r, rule B.derivable1_refl)
  qed
  show ?thesis
    by (rule B.derivable1_trans[OF h1], rule B.derivable1_trans[OF h2],
        rule B.derivable1_trans[OF h3], rule B.derivable1_trans[OF h4],
        rule B.derivable1_trans[OF h5 h6])
qed

lemma aux_derivable1_sepcon_coq_prop_andp_l:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and truep ("TT")
    and wand (infixr "-\<star>\<^sub>p" 55)
  assumes A: "AndDeduction andp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
    and W: "WandDeduction sepcon wand derivable1"
    and C: "CoqPropDeduction truep coq_prop derivable1"
  shows "(P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R)) |-- ((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R))"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret Adj: ImpAndAdjointDeduction impp andp derivable1 by fact
  interpret W: WandDeduction sepcon wand derivable1 by fact
  interpret C: CoqPropDeduction truep coq_prop derivable1 by fact
  have cq_to_imp:
    "(\<lceil>Q\<rceil>\<^sub>p) |-- (R \<longrightarrow>\<^sub>p (P -\<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)))"
  proof (rule C.derivable1s_coq_prop_l)
    assume q: Q
    have base: "((TT && R) \<star>\<^sub>p P) |-- (\<lceil>Q\<rceil>\<^sub>p)"
      by (rule C.derivable1s_coq_prop_r[OF q])
    have wand_step: "(TT && R) |-- (P -\<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p))"
      using W.derivable1s_wand_sepcon_adjoint base by blast
    show "TT |-- (R \<longrightarrow>\<^sub>p (P -\<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)))"
      using Adj.derivable1s_impp_andp_adjoint wand_step by blast
  qed
  have and_to_wand:
    "((\<lceil>Q\<rceil>\<^sub>p) && R) |-- (P -\<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p))"
    using Adj.derivable1s_impp_andp_adjoint cq_to_imp by blast
  have commuted: "(((\<lceil>Q\<rceil>\<^sub>p) && R) \<star>\<^sub>p P) |-- (\<lceil>Q\<rceil>\<^sub>p)"
    using W.derivable1s_wand_sepcon_adjoint and_to_wand by blast
  have first: "(P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R)) |-- (\<lceil>Q\<rceil>\<^sub>p)"
    by (rule B.derivable1_trans[OF S.derivable1_sepcon_comm commuted])
  have second: "(P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R)) |-- (P \<star>\<^sub>p R)"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl A.derivable1_andp_elim2])
  show ?thesis by (rule A.derivable1s_truep_intros[OF first second])
qed

lemma aux_derivable1_sepcon_coq_prop_andp_r:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and truep ("TT")
  assumes A: "AndDeduction andp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
    and C: "CoqPropDeduction truep coq_prop derivable1"
  shows "((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R)) |-- (P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R))"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret Adj: ImpAndAdjointDeduction impp andp derivable1 by fact
  interpret C: CoqPropDeduction truep coq_prop derivable1 by fact
  have cq_to_imp:
    "(\<lceil>Q\<rceil>\<^sub>p) |-- ((P \<star>\<^sub>p R) \<longrightarrow>\<^sub>p (P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R)))"
  proof (rule C.derivable1s_coq_prop_l)
    assume q: Q
    have r_and: "R |-- ((\<lceil>Q\<rceil>\<^sub>p) && R)"
      by (rule A.derivable1s_truep_intros[OF C.derivable1s_coq_prop_r[OF q]
          B.derivable1_refl])
    have sep_step: "(P \<star>\<^sub>p R) |-- (P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R))"
      by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl r_and])
    have source_step:
      "(TT && (P \<star>\<^sub>p R)) |-- (P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R))"
      by (rule B.derivable1_trans[OF A.derivable1_andp_elim2 sep_step])
    show "TT |-- ((P \<star>\<^sub>p R) \<longrightarrow>\<^sub>p (P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R)))"
      using Adj.derivable1s_impp_andp_adjoint source_step by blast
  qed
  show ?thesis using Adj.derivable1s_impp_andp_adjoint cq_to_imp by blast
qed

end

locale sepcon_andp_prop =
  SepconLanguage sepcon + AndLanguage andp + CoqPropLanguage coq_prop + Derivable1 derivable1
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and coq_prop :: "bool \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_sepcon_coq_prop_andp_l:
      "\<And>P Q R. ((P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R)) |-- ((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R)))"
    and derivable1_sepcon_coq_prop_andp_r:
      "\<And>P Q R. (((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R)) |-- (P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R)))"

context
  fixes andp coq_prop derivable1 sepcon
  assumes B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and SAP: "sepcon_andp_prop sepcon andp coq_prop derivable1"
begin
notation andp (infixl "&&" 65)
notation coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
notation derivable1 (infix "|--" 40)
notation sepcon (infixl "\<star>\<^sub>p" 65)

interpretation B: BasicDeduction derivable1 by fact
interpretation S: SepconDeduction sepcon derivable1 by fact
interpretation SAP: sepcon_andp_prop sepcon andp coq_prop derivable1 by fact

lemma aux_derivable1_sepcon_andp_coq_prop_l:
  shows "(P \<star>\<^sub>p (Q && (\<lceil>R\<rceil>\<^sub>p))) |-- ((\<lceil>R\<rceil>\<^sub>p) && (P \<star>\<^sub>p Q))"
proof -
  have swap: "(Q && (\<lceil>R\<rceil>\<^sub>p)) |-- ((\<lceil>R\<rceil>\<^sub>p) && Q)"
    by (rule derivable1_andp_comm[OF A])
  have lifted: "(P \<star>\<^sub>p (Q && (\<lceil>R\<rceil>\<^sub>p))) |-- (P \<star>\<^sub>p ((\<lceil>R\<rceil>\<^sub>p) && Q))"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl swap])
  show ?thesis by (rule B.derivable1_trans[OF lifted
      SAP.derivable1_sepcon_coq_prop_andp_l])
qed

lemma aux_derivable1_sepcon_andp_coq_prop_r:
  shows "((\<lceil>R\<rceil>\<^sub>p) && (P \<star>\<^sub>p Q)) |-- (P \<star>\<^sub>p (Q && (\<lceil>R\<rceil>\<^sub>p)))"
proof -
  have first: "((\<lceil>R\<rceil>\<^sub>p) && (P \<star>\<^sub>p Q)) |-- (P \<star>\<^sub>p ((\<lceil>R\<rceil>\<^sub>p) && Q))"
    by (rule SAP.derivable1_sepcon_coq_prop_andp_r)
  have swap: "((\<lceil>R\<rceil>\<^sub>p) && Q) |-- (Q && (\<lceil>R\<rceil>\<^sub>p))"
    by (rule derivable1_andp_comm[OF A])
  have lifted: "(P \<star>\<^sub>p ((\<lceil>R\<rceil>\<^sub>p) && Q)) |-- (P \<star>\<^sub>p (Q && (\<lceil>R\<rceil>\<^sub>p)))"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl swap])
  show ?thesis by (rule B.derivable1_trans[OF first lifted])
qed

lemma aux_derivable1_coq_prop_andp_sepcon_l:
  shows "(((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R) |-- ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R))"
proof -
  have h1: "(((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R) |-- (R \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && Q))" by (rule S.derivable1_sepcon_comm)
  have h2: "(R \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && Q)) |-- ((\<lceil>P\<rceil>\<^sub>p) && (R \<star>\<^sub>p Q))"
    by (rule SAP.derivable1_sepcon_coq_prop_andp_l)
  have h3: "((\<lceil>P\<rceil>\<^sub>p) && (R \<star>\<^sub>p Q)) |-- ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R))"
    by (rule derivable1s_andp_mono[OF B A B.derivable1_refl
        S.derivable1_sepcon_comm])
  show ?thesis by (rule B.derivable1_trans[OF h1],
      rule B.derivable1_trans[OF h2 h3])
qed

lemma aux_derivable1_coq_prop_andp_sepcon_r:
  shows "((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)) |-- (((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R)"
proof -
  have h1: "((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)) |-- ((\<lceil>P\<rceil>\<^sub>p) && (R \<star>\<^sub>p Q))"
    by (rule derivable1s_andp_mono[OF B A B.derivable1_refl
        S.derivable1_sepcon_comm])
  have h2: "((\<lceil>P\<rceil>\<^sub>p) && (R \<star>\<^sub>p Q)) |-- (R \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && Q))"
    by (rule SAP.derivable1_sepcon_coq_prop_andp_r)
  have h3: "(R \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && Q)) |-- (((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R)" by (rule S.derivable1_sepcon_comm)
  show ?thesis by (rule B.derivable1_trans[OF h1],
      rule B.derivable1_trans[OF h2 h3])
qed

lemma aux_derivable1_andp_coq_prop_sepcon_l:
  shows "((P && (\<lceil>Q\<rceil>\<^sub>p)) \<star>\<^sub>p R) |-- ((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R))"
proof -
  have swap: "(P && (\<lceil>Q\<rceil>\<^sub>p)) |-- ((\<lceil>Q\<rceil>\<^sub>p) && P)"
    by (rule derivable1_andp_comm[OF A])
  have lifted: "((P && (\<lceil>Q\<rceil>\<^sub>p)) \<star>\<^sub>p R) |-- (((\<lceil>Q\<rceil>\<^sub>p) && P) \<star>\<^sub>p R)"
    by (rule S.derivable1_sepcon_mono[OF swap B.derivable1_refl])
  show ?thesis by (rule B.derivable1_trans[OF lifted
      aux_derivable1_coq_prop_andp_sepcon_l])
qed

lemma aux_derivable1_andp_coq_prop_sepcon_r:
  shows "((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R)) |-- ((P && (\<lceil>Q\<rceil>\<^sub>p)) \<star>\<^sub>p R)"
proof -
  have first: "((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R)) |-- (((\<lceil>Q\<rceil>\<^sub>p) && P) \<star>\<^sub>p R)"
    by (rule aux_derivable1_coq_prop_andp_sepcon_r)
  have swap: "((\<lceil>Q\<rceil>\<^sub>p) && P) |-- (P && (\<lceil>Q\<rceil>\<^sub>p))"
    by (rule derivable1_andp_comm[OF A])
  have lifted: "(((\<lceil>Q\<rceil>\<^sub>p) && P) \<star>\<^sub>p R) |-- ((P && (\<lceil>Q\<rceil>\<^sub>p)) \<star>\<^sub>p R)"
    by (rule S.derivable1_sepcon_mono[OF swap B.derivable1_refl])
  show ?thesis by (rule B.derivable1_trans[OF first lifted])
qed

end

locale sepcon_andp_prop_ext =
  SepconLanguage sepcon + AndLanguage andp + CoqPropLanguage coq_prop + Derivable1 derivable1
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and coq_prop :: "bool \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_sepcon_andp_coq_prop_l:
      "\<And>P Q R. ((P \<star>\<^sub>p (Q && (\<lceil>R\<rceil>\<^sub>p))) |-- ((\<lceil>R\<rceil>\<^sub>p) && (P \<star>\<^sub>p Q)))"
    and derivable1_sepcon_andp_coq_prop_r:
      "\<And>P Q R. (((\<lceil>R\<rceil>\<^sub>p) && (P \<star>\<^sub>p Q)) |-- (P \<star>\<^sub>p (Q && (\<lceil>R\<rceil>\<^sub>p))))"
    and derivable1_coq_prop_andp_sepcon_l:
      "\<And>P Q R. ((((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R) |-- ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)))"
    and derivable1_coq_prop_andp_sepcon_r:
      "\<And>P Q R. (((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)) |-- (((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R))"
    and derivable1_andp_coq_prop_sepcon_l:
      "\<And>P Q R. (((P && (\<lceil>Q\<rceil>\<^sub>p)) \<star>\<^sub>p R) |-- ((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R)))"
    and derivable1_andp_coq_prop_sepcon_r:
      "\<And>P Q R. (((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R)) |-- ((P && (\<lceil>Q\<rceil>\<^sub>p)) \<star>\<^sub>p R))"

context
  fixes derivable1 logic_equiv
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
begin
notation logic_equiv (infix "--||--" 39)

interpretation ED: EquivDerivable1 derivable1 logic_equiv by fact

lemma logic_equiv_sepcon_coq_prop_andp:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes SAP: "sepcon_andp_prop sepcon andp coq_prop derivable1"
  shows "(P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R)) --||-- ((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R))"
proof -
  interpret SAP: sepcon_andp_prop sepcon andp coq_prop derivable1 by fact
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF SAP.derivable1_sepcon_coq_prop_andp_l
        SAP.derivable1_sepcon_coq_prop_andp_r])
qed

lemma logic_equiv_coq_prop_andp_sepcon:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes X: "sepcon_andp_prop_ext sepcon andp coq_prop derivable1"
  shows "(((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R) --||-- ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R))"
proof -
  interpret X: sepcon_andp_prop_ext sepcon andp coq_prop derivable1 by fact
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF X.derivable1_coq_prop_andp_sepcon_l
        X.derivable1_coq_prop_andp_sepcon_r])
qed

end

context
  fixes derivable1
  assumes B: "BasicDeduction derivable1"
begin
notation derivable1 (infix "|--" 40)

interpretation B: BasicDeduction derivable1 by fact

lemma logic_equiv_coq_prop_andp_sepcon_truep:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and logic_equiv (infix "--||--" 39)
    and sepcon (infixl "\<star>\<^sub>p" 65)
    and truep ("TT")
  assumes A: "AndDeduction andp derivable1"
    and T: "TrueDeduction truep derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and ED: "EquivDerivable1 derivable1 logic_equiv"
    and SAP: "sepcon_andp_prop sepcon andp coq_prop derivable1"
  shows "(P \<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)) --||-- ((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p TT))"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret T: TrueDeduction truep derivable1 by fact
  interpret S: SepconDeduction sepcon derivable1 by fact
  interpret ED: EquivDerivable1 derivable1 logic_equiv by fact
  interpret SAP: sepcon_andp_prop sepcon andp coq_prop derivable1 by fact
  have cq_and_true: "(\<lceil>Q\<rceil>\<^sub>p) |-- ((\<lceil>Q\<rceil>\<^sub>p) && TT)"
    by (rule A.derivable1s_truep_intros[OF B.derivable1_refl
        T.derivable1_truep_intros])
  have to_and: "(P \<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)) |-- (P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && TT))"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl cq_and_true])
  have fwd: "(P \<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)) |-- ((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p TT))"
    by (rule B.derivable1_trans[OF to_and
        SAP.derivable1_sepcon_coq_prop_andp_l])
  have from_and: "((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p TT)) |-- (P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && TT))"
    by (rule SAP.derivable1_sepcon_coq_prop_andp_r)
  have drop_true: "(P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && TT)) |-- (P \<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p))"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl
        A.derivable1_andp_elim1])
  have bwd: "((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p TT)) |-- (P \<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p))"
    by (rule B.derivable1_trans[OF from_and drop_true])
  show ?thesis unfolding ED.logic_equiv_derivable1
    by (rule conjI[OF fwd bwd])
qed

lemma Derived_sepcon_andp_prop:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes S: "SepconDeduction sepcon derivable1"
    and A: "AndDeduction andp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
    and W: "WandDeduction sepcon wand derivable1"
    and C: "CoqPropDeduction truep coq_prop derivable1"
  shows "sepcon_andp_prop sepcon andp coq_prop derivable1"
proof
  show "\<And>P Q R. ((P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R)) |-- ((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R)))"
    by (rule aux_derivable1_sepcon_coq_prop_andp_l[OF B S A Adj W C])
  show "\<And>P Q R. (((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R)) |-- (P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R)))"
    by (rule aux_derivable1_sepcon_coq_prop_andp_r[OF B S A Adj C])
qed

lemma Derived_sepcon_andp_prop_ext:
  assumes A: "AndDeduction andp derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and SAP: "sepcon_andp_prop sepcon andp coq_prop derivable1"
  shows "sepcon_andp_prop_ext sepcon andp coq_prop derivable1"
  by standard
    (rule aux_derivable1_sepcon_andp_coq_prop_l[OF B A S SAP],
     rule aux_derivable1_sepcon_andp_coq_prop_r[OF B A S SAP],
     rule aux_derivable1_coq_prop_andp_sepcon_l[OF B A S SAP],
     rule aux_derivable1_coq_prop_andp_sepcon_r[OF B A S SAP],
     rule aux_derivable1_andp_coq_prop_sepcon_l[OF B A S SAP],
     rule aux_derivable1_andp_coq_prop_sepcon_r[OF B A S SAP])

lemma derivable1_iter_sepcon_coq_prop_andp_l_:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes A: "AndDeduction andp derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and E: "EmpDeduction sepcon emp derivable1"
    and I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
    and SAP: "sepcon_andp_prop sepcon andp coq_prop derivable1"
    and X: "sepcon_andp_prop_ext sepcon andp coq_prop derivable1"
  shows "(iter_sepcon (xs1 @ (((\<lceil>P\<rceil>\<^sub>p) && x2) # xs3))) |-- ((\<lceil>P\<rceil>\<^sub>p) && iter_sepcon (xs1 @ (x2 # xs3)))"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret S: SepconDeduction sepcon derivable1 by fact
  interpret SAP: sepcon_andp_prop sepcon andp coq_prop derivable1 by fact
  interpret X: sepcon_andp_prop_ext sepcon andp coq_prop derivable1 by fact
  have h1: "(iter_sepcon (xs1 @ (((\<lceil>P\<rceil>\<^sub>p) && x2) # xs3))) |-- (iter_sepcon xs1 \<star>\<^sub>p iter_sepcon (((\<lceil>P\<rceil>\<^sub>p) && x2) # xs3))"
    by (rule itersepcon_app2[OF B S E I])
  have h2: "(iter_sepcon xs1 \<star>\<^sub>p iter_sepcon (((\<lceil>P\<rceil>\<^sub>p) && x2) # xs3)) |-- (iter_sepcon xs1 \<star>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) && x2) \<star>\<^sub>p iter_sepcon xs3))"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl
        itersepcon_cons1[OF B S I]])
  have h3: "(iter_sepcon xs1 \<star>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) && x2) \<star>\<^sub>p iter_sepcon xs3)) |-- ((iter_sepcon xs1 \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && x2)) \<star>\<^sub>p iter_sepcon xs3)"
    by (rule S.derivable1_sepcon_assoc1)
  have h4: "((iter_sepcon xs1 \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && x2)) \<star>\<^sub>p iter_sepcon xs3) |-- (((\<lceil>P\<rceil>\<^sub>p) && (iter_sepcon xs1 \<star>\<^sub>p x2)) \<star>\<^sub>p iter_sepcon xs3)"
    by (rule S.derivable1_sepcon_mono[OF
        SAP.derivable1_sepcon_coq_prop_andp_l B.derivable1_refl])
  have h5: "(((\<lceil>P\<rceil>\<^sub>p) && (iter_sepcon xs1 \<star>\<^sub>p x2)) \<star>\<^sub>p iter_sepcon xs3) |-- ((\<lceil>P\<rceil>\<^sub>p) && ((iter_sepcon xs1 \<star>\<^sub>p x2) \<star>\<^sub>p iter_sepcon xs3))"
    by (rule X.derivable1_coq_prop_andp_sepcon_l)
  have tail: "((iter_sepcon xs1 \<star>\<^sub>p x2) \<star>\<^sub>p iter_sepcon xs3) |-- (iter_sepcon (xs1 @ (x2 # xs3)))"
  proof -
    have t1: "((iter_sepcon xs1 \<star>\<^sub>p x2) \<star>\<^sub>p iter_sepcon xs3) |-- (iter_sepcon xs1 \<star>\<^sub>p (x2 \<star>\<^sub>p iter_sepcon xs3))"
      by (rule derivable1_sepcon_assoc2[OF B S])
    have t2: "(iter_sepcon xs1 \<star>\<^sub>p (x2 \<star>\<^sub>p iter_sepcon xs3)) |-- (iter_sepcon xs1 \<star>\<^sub>p iter_sepcon (x2 # xs3))"
      by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl
          itersepcon_cons2[OF B S I]])
    have t3: "(iter_sepcon xs1 \<star>\<^sub>p iter_sepcon (x2 # xs3)) |-- (iter_sepcon (xs1 @ (x2 # xs3)))"
      by (rule itersepcon_app1[OF B S E I])
    show ?thesis by (rule B.derivable1_trans[OF t1],
        rule B.derivable1_trans[OF t2 t3])
  qed
  have h6: "((\<lceil>P\<rceil>\<^sub>p) && ((iter_sepcon xs1 \<star>\<^sub>p x2) \<star>\<^sub>p iter_sepcon xs3)) |-- ((\<lceil>P\<rceil>\<^sub>p) && iter_sepcon (xs1 @ (x2 # xs3)))"
    by (rule derivable1s_andp_mono[OF B A B.derivable1_refl tail])
  show ?thesis
    by (rule B.derivable1_trans[OF h1], rule B.derivable1_trans[OF h2],
        rule B.derivable1_trans[OF h3], rule B.derivable1_trans[OF h4],
        rule B.derivable1_trans[OF h5 h6])
qed

end

locale Iter_sepcon_andp_prop =
  IterSepconLanguage iter_sepcon + AndLanguage andp + CoqPropLanguage coq_prop + Derivable1 derivable1
  for iter_sepcon :: "'e list \<Rightarrow> 'e"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and coq_prop :: "bool \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_iter_sepcon_coq_prop_andp_l:
    "\<And>xs1 P x2 xs3. (iter_sepcon (xs1 @ (((\<lceil>P\<rceil>\<^sub>p) && x2) # xs3)) |-- ((\<lceil>P\<rceil>\<^sub>p) && iter_sepcon (xs1 @ (x2 # xs3))))"

lemma Derived_derivable1_iter_sepcon_coq_prop_andp_l:
  assumes B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and E: "EmpDeduction sepcon emp derivable1"
    and I: "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
    and SAP: "sepcon_andp_prop sepcon andp coq_prop derivable1"
    and X: "sepcon_andp_prop_ext sepcon andp coq_prop derivable1"
  shows "Iter_sepcon_andp_prop iter_sepcon andp coq_prop derivable1"
  by standard
    (rule derivable1_iter_sepcon_coq_prop_andp_l_[OF B A S E I SAP X])

end
