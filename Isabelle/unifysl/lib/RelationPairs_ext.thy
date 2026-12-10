theory RelationPairs_ext
  imports "./Bisimulation"
begin

text \<open>
  Rocq: Rocq/unifysl/lib/RelationPairs_ext.v
  Rocq SHA-256: DC173040CE52095EA0F8C6A2883ED9D6CB362CFD458040646DC2885472C23D41
  Lean: Lean/unifysl/Unifysl/Lib/RelationPairs_ext.lean
  Lean SHA-256: D51A3E1BDD8025765847C9DBE8E408A6DD83BF02DDE3A5B3DA1C425D7649BE77
  Product, option, sum, pointwise, equality and total relation constructors
  are kept relational and do not install global type-class instances.
\<close>

definition PreOrder :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "PreOrder R \<longleftrightarrow> Reflexive R \<and> Transitive R"

lemma PreOrder_Reflexive: "PreOrder R \<Longrightarrow> Reflexive R"
  by (simp add: PreOrder_def)

lemma PreOrder_Transitive: "PreOrder R \<Longrightarrow> Transitive R"
  by (simp add: PreOrder_def)

lemma eq_Reflexive: "Reflexive (=)"
  by (simp add: Reflexive_def)

lemma eq_Transitive: "Transitive (=)"
  by (simp add: Transitive_def)

lemma eq_preorder: "PreOrder (=)"
  by (simp add: PreOrder_def eq_Reflexive eq_Transitive)

definition RelProd ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow>
    ('a \<times> 'b) \<Rightarrow> ('a \<times> 'b) \<Rightarrow> bool" where
  "RelProd RA RB x y \<longleftrightarrow> RA (fst x) (fst y) \<and> RB (snd x) (snd y)"

lemma RelProd_Reflexive:
  "Reflexive RA \<Longrightarrow> Reflexive RB \<Longrightarrow> Reflexive (RelProd RA RB)"
  unfolding Reflexive_def RelProd_def by blast

lemma RelProd_Transitive:
  "Transitive RA \<Longrightarrow> Transitive RB \<Longrightarrow> Transitive (RelProd RA RB)"
  unfolding Transitive_def RelProd_def by blast

lemma RelProd_Preorder:
  "PreOrder RA \<Longrightarrow> PreOrder RB \<Longrightarrow> PreOrder (RelProd RA RB)"
  unfolding PreOrder_def by (blast intro: RelProd_Reflexive RelProd_Transitive)

lemma RelProd_PartialFunctional:
  "PartialFunctional RA \<Longrightarrow> PartialFunctional RB \<Longrightarrow>
    PartialFunctional (RelProd RA RB)"
  unfolding PartialFunctional_def partial_functional_def RelProd_def
  by (auto simp: prod_eq_iff)

lemma RelProd_Bisimulation:
  "Bisimulation BA RA \<Longrightarrow> Bisimulation BB RB \<Longrightarrow>
    Bisimulation (RelProd BA BB) (RelProd RA RB)"
proof -
  assume hA: "Bisimulation BA RA" and hB: "Bisimulation BB RB"
  show "Bisimulation (RelProd BA BB) (RelProd RA RB)"
    unfolding Bisimulation_def bisimulation_def
  proof (intro allI impI)
    fix m n :: "'a \<times> 'b"
    obtain m1 m2 where m: "m = (m1,m2)" by (cases m)
    obtain n1 n2 where n: "n = (n1,n2)" by (cases n)
    assume hmn: "RelProd BA BB m n"
    have hBA: "BA m1 n1" and hBB: "BB m2 n2"
      using hmn unfolding m n RelProd_def by auto
    show "(\<forall>m'. RelProd RA RB m m' \<longrightarrow>
        (\<exists>n'. RelProd RA RB n n' \<and> RelProd BA BB m' n')) \<and>
      (\<forall>n'. RelProd RA RB n n' \<longrightarrow>
        (\<exists>m'. RelProd RA RB m m' \<and> RelProd BA BB m' n'))"
    proof
      show "\<forall>m'. RelProd RA RB m m' \<longrightarrow>
        (\<exists>n'. RelProd RA RB n n' \<and> RelProd BA BB m' n')"
      proof (intro allI impI)
        fix m' :: "'a \<times> 'b"
        obtain m1' m2' where m': "m' = (m1',m2')" by (cases m')
        assume hmm': "RelProd RA RB m m'"
        have hRA: "RA m1 m1'" and hRB: "RB m2 m2'"
          using hmm' unfolding m m' RelProd_def by auto
        from bis_l[OF hA hBA hRA] obtain n1'
          where nRA: "RA n1 n1'" and nBA: "BA m1' n1'" by auto
        from bis_l[OF hB hBB hRB] obtain n2'
          where nRB: "RB n2 n2'" and nBB: "BB m2' n2'" by auto
        show "\<exists>n'. RelProd RA RB n n' \<and> RelProd BA BB m' n'"
          unfolding n m' RelProd_def using nRA nBA nRB nBB by auto
      qed
      show "\<forall>n'. RelProd RA RB n n' \<longrightarrow>
        (\<exists>m'. RelProd RA RB m m' \<and> RelProd BA BB m' n')"
      proof (intro allI impI)
        fix n' :: "'a \<times> 'b"
        obtain n1' n2' where n': "n' = (n1',n2')" by (cases n')
        assume hnn': "RelProd RA RB n n'"
        have hRA: "RA n1 n1'" and hRB: "RB n2 n2'"
          using hnn' unfolding n n' RelProd_def by auto
        from bis_r[OF hA hBA hRA] obtain m1'
          where mRA: "RA m1 m1'" and mBA: "BA m1' n1'" by auto
        from bis_r[OF hB hBB hRB] obtain m2'
          where mRB: "RB m2 m2'" and mBB: "BB m2' n2'" by auto
        show "\<exists>m'. RelProd RA RB m m' \<and> RelProd BA BB m' n'"
          unfolding m n' RelProd_def using mRA mBA mRB mBB by auto
      qed
    qed
  qed
qed

lemma RelProd_Inclusion:
  "Inclusion RA SA \<Longrightarrow> Inclusion RB SB \<Longrightarrow>
    Inclusion (RelProd RA RB) (RelProd SA SB)"
  unfolding Inclusion_def inclusion_def RelProd_def by blast

lemma pointwise_reflexive:
  "Reflexive R \<Longrightarrow> Reflexive (pointwise_relation R)"
  unfolding Reflexive_def pointwise_relation_def by blast

lemma pointwise_transitive:
  "Transitive R \<Longrightarrow> Transitive (pointwise_relation R)"
  unfolding Transitive_def pointwise_relation_def by blast

lemma pointwise_preorder:
  "PreOrder R \<Longrightarrow> PreOrder (pointwise_relation R)"
  unfolding PreOrder_def by (blast intro: pointwise_reflexive pointwise_transitive)

inductive option00_relation ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a option \<Rightarrow> 'a option \<Rightarrow> bool" for R where
  None_None_option00: "option00_relation R None None"
| Some_Some_option00: "R a b \<Longrightarrow> option00_relation R (Some a) (Some b)"

inductive option01_relation ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a option \<Rightarrow> 'a option \<Rightarrow> bool" for R where
  None_None_option01: "option01_relation R None None"
| None_Some_option01: "option01_relation R None (Some a)"
| Some_Some_option01: "R a b \<Longrightarrow> option01_relation R (Some a) (Some b)"

lemma option00_relation_rel_option:
  "option00_relation R x y \<longleftrightarrow> rel_option R x y"
  by (cases x; cases y;
      auto elim: option00_relation.cases intro: option00_relation.intros)

lemma option00_reflexive: "Reflexive R \<Longrightarrow> Reflexive (option00_relation R)"
  unfolding Reflexive_def
  by (intro impI allI, rename_tac x, case_tac x)
    (auto intro: option00_relation.intros)

lemma option01_reflexive: "Reflexive R \<Longrightarrow> Reflexive (option01_relation R)"
  unfolding Reflexive_def
  by (intro impI allI, rename_tac x, case_tac x)
    (auto intro: option01_relation.intros)

lemma option00_symmetric: "Symmetric R \<Longrightarrow> Symmetric (option00_relation R)"
proof -
  assume h: "Symmetric R"
  show "Symmetric (option00_relation R)"
    unfolding Symmetric_def
  proof (intro allI impI)
    fix x y
    assume hxy: "option00_relation R x y"
    from hxy show "option00_relation R y x"
    proof induction
      case None_None_option00
      then show ?case by (rule option00_relation.None_None_option00)
    next
      case (Some_Some_option00 a b)
      have "R b a" using h Some_Some_option00.hyps unfolding Symmetric_def by auto
      then show ?case by (rule option00_relation.Some_Some_option00)
    qed
  qed
qed

lemma option00_transitive: "Transitive R \<Longrightarrow> Transitive (option00_relation R)"
proof -
  assume h: "Transitive R"
  show "Transitive (option00_relation R)"
    unfolding Transitive_def
  proof (intro allI impI)
    fix x y z
    assume hxy: "option00_relation R x y" and hyz: "option00_relation R y z"
    have tr: "\<And>a b c. R a b \<Longrightarrow> R b c \<Longrightarrow> R a c"
      using h unfolding Transitive_def by auto
    from hxy hyz show "option00_relation R x z"
      by (cases x; cases y; cases z;
        auto elim: option00_relation.cases intro: option00_relation.intros tr)
  qed
qed

lemma option01_transitive: "Transitive R \<Longrightarrow> Transitive (option01_relation R)"
proof -
  assume h: "Transitive R"
  show "Transitive (option01_relation R)"
    unfolding Transitive_def
  proof (intro allI impI)
    fix x y z
    assume hxy: "option01_relation R x y" and hyz: "option01_relation R y z"
    have tr: "\<And>a b c. R a b \<Longrightarrow> R b c \<Longrightarrow> R a c"
      using h unfolding Transitive_def by auto
    from hxy hyz show "option01_relation R x z"
      by (cases x; cases y; cases z;
        auto elim: option01_relation.cases intro: option01_relation.intros tr)
  qed
qed

lemma option00_preorder: "PreOrder R \<Longrightarrow> PreOrder (option00_relation R)"
  unfolding PreOrder_def by (blast intro: option00_reflexive option00_transitive)

lemma option01_preorder: "PreOrder R \<Longrightarrow> PreOrder (option01_relation R)"
  unfolding PreOrder_def by (blast intro: option01_reflexive option01_transitive)

lemma option00_equiv:
  "Reflexive R \<Longrightarrow> Symmetric R \<Longrightarrow> Transitive R \<Longrightarrow>
    Reflexive (option00_relation R) \<and> Symmetric (option00_relation R) \<and>
      Transitive (option00_relation R)"
  by (blast intro: option00_reflexive option00_symmetric option00_transitive)

inductive sum00_relation ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow>
    ('a + 'b) \<Rightarrow> ('a + 'b) \<Rightarrow> bool" for RA RB where
  sum00_ll: "RA a1 a2 \<Longrightarrow> sum00_relation RA RB (Inl a1) (Inl a2)"
| sum00_rr: "RB b1 b2 \<Longrightarrow> sum00_relation RA RB (Inr b1) (Inr b2)"

inductive sum01_relation ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow>
    ('a + 'b) \<Rightarrow> ('a + 'b) \<Rightarrow> bool" for RA RB where
  sum01_ll: "RA a1 a2 \<Longrightarrow> sum01_relation RA RB (Inl a1) (Inl a2)"
| sum01_lr: "sum01_relation RA RB (Inl a) (Inr b)"
| sum01_rr: "RB b1 b2 \<Longrightarrow> sum01_relation RA RB (Inr b1) (Inr b2)"

lemma sum00_relation_rel_sum:
  "sum00_relation RA RB x y \<longleftrightarrow> rel_sum RA RB x y"
  by (cases x; cases y;
      auto elim: sum00_relation.cases intro: sum00_relation.intros)

lemma sum00_reflexive:
  "Reflexive RA \<Longrightarrow> Reflexive RB \<Longrightarrow> Reflexive (sum00_relation RA RB)"
  unfolding Reflexive_def
  by (intro impI impI allI, rename_tac x, case_tac x)
    (auto intro: sum00_relation.intros)

lemma sum01_reflexive:
  "Reflexive RA \<Longrightarrow> Reflexive RB \<Longrightarrow> Reflexive (sum01_relation RA RB)"
  unfolding Reflexive_def
  by (intro impI impI allI, rename_tac x, case_tac x)
    (auto intro: sum01_relation.intros)

lemma isabelle_sum00_ll_iff:
  "sum00_relation RA RB (Inl a) (Inl b) \<longleftrightarrow> RA a b"
  by (auto elim: sum00_relation.cases intro: sum00_relation.sum00_ll)

lemma isabelle_sum00_lr_iff:
  "\<not> sum00_relation RA RB (Inl a) (Inr b)"
  by (auto elim: sum00_relation.cases)

lemma isabelle_sum00_rl_iff:
  "\<not> sum00_relation RA RB (Inr a) (Inl b)"
  by (auto elim: sum00_relation.cases)

lemma isabelle_sum00_rr_iff:
  "sum00_relation RA RB (Inr a) (Inr b) \<longleftrightarrow> RB a b"
  by (auto elim: sum00_relation.cases intro: sum00_relation.sum00_rr)

lemma isabelle_sum01_ll_iff:
  "sum01_relation RA RB (Inl a) (Inl b) \<longleftrightarrow> RA a b"
  by (auto elim: sum01_relation.cases intro: sum01_relation.sum01_ll)

lemma isabelle_sum01_lr:
  "sum01_relation RA RB (Inl a) (Inr b)"
  by (rule sum01_relation.sum01_lr)

lemma isabelle_sum01_rl_iff:
  "\<not> sum01_relation RA RB (Inr a) (Inl b)"
  by (auto elim: sum01_relation.cases)

lemma isabelle_sum01_rr_iff:
  "sum01_relation RA RB (Inr a) (Inr b) \<longleftrightarrow> RB a b"
  by (auto elim: sum01_relation.cases intro: sum01_relation.sum01_rr)

lemma sum00_transitive:
  "Transitive RA \<Longrightarrow> Transitive RB \<Longrightarrow> Transitive (sum00_relation RA RB)"
proof -
  assume hA: "Transitive RA" and hB: "Transitive RB"
  show "Transitive (sum00_relation RA RB)"
    unfolding Transitive_def
  proof (intro allI impI)
    fix x y z
    assume hxy: "sum00_relation RA RB x y" and hyz: "sum00_relation RA RB y z"
    from hxy hyz hA hB show "sum00_relation RA RB x z"
      unfolding Transitive_def
      by (cases x; cases y; cases z;
        simp_all only: isabelle_sum00_ll_iff isabelle_sum00_lr_iff
          isabelle_sum00_rl_iff isabelle_sum00_rr_iff)
  qed
qed

lemma sum01_transitive:
  "Transitive RA \<Longrightarrow> Transitive RB \<Longrightarrow> Transitive (sum01_relation RA RB)"
proof -
  assume hA: "Transitive RA" and hB: "Transitive RB"
  show "Transitive (sum01_relation RA RB)"
    unfolding Transitive_def
  proof (intro allI impI)
    fix x y z
    assume hxy: "sum01_relation RA RB x y" and hyz: "sum01_relation RA RB y z"
    from hxy hyz hA hB show "sum01_relation RA RB x z"
      unfolding Transitive_def
      by (cases x; cases y; cases z;
        simp_all only: isabelle_sum01_ll_iff isabelle_sum01_lr
          isabelle_sum01_rl_iff isabelle_sum01_rr_iff)
  qed
qed

lemma sum00_preorder:
  "PreOrder RA \<Longrightarrow> PreOrder RB \<Longrightarrow> PreOrder (sum00_relation RA RB)"
  unfolding PreOrder_def by (blast intro: sum00_reflexive sum00_transitive)

lemma sum01_preorder:
  "PreOrder RA \<Longrightarrow> PreOrder RB \<Longrightarrow> PreOrder (sum01_relation RA RB)"
  unfolding PreOrder_def by (blast intro: sum01_reflexive sum01_transitive)

definition true_relation :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "true_relation _ _ \<longleftrightarrow> True"

lemma true_reflexive: "Reflexive true_relation"
  by (simp add: Reflexive_def true_relation_def)

lemma true_transitive: "Transitive true_relation"
  by (simp add: Transitive_def true_relation_def)

lemma true_preorder: "PreOrder true_relation"
  by (simp add: PreOrder_def true_reflexive true_transitive)

end
