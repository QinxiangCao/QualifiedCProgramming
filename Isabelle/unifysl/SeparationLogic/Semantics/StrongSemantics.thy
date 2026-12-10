theory StrongSemantics
  imports "../Model/OrderedSA"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/Semantics/StrongSemantics.v
  Rocq SHA-256: AB5E2F17DD67117C9EEF283AFAA2F3BB273DE5D9E131A0771D2D133B8BA38668
  Lean: Lean/unifysl/Unifysl/SeparationLogic/Semantics/StrongSemantics.lean
  Lean SHA-256: 44B709416B956EB4340A5F404980543D96D8F1DB36E9A362A1DBDDBB045D93CB
\<close>

definition StrongSemantics_sepcon ::
  "'w Relation \<Rightarrow> ('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "StrongSemantics_sepcon R join X Y =
    {m. \<exists>m0 m1 m2. R m0 m \<and> join m1 m2 m0 \<and> m1 \<in> X \<and> m2 \<in> Y}"

definition StrongSemantics_wand ::
  "'w Relation \<Rightarrow> ('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "StrongSemantics_wand R join X Y =
    {m. \<forall>m0 m1 m2. R m m0 \<longrightarrow> join m0 m1 m2 \<longrightarrow>
      m1 \<in> X \<longrightarrow> m2 \<in> Y}"

locale StrongSemantics = Relation R + Join join
  for R :: "'w Relation"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"
begin

definition sepcon :: "'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "sepcon = StrongSemantics_sepcon R join"

definition wand :: "'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "wand = StrongSemantics_wand R join"

end

definition StrongSemantics_sepcon_on ::
  "'w soft_type \<Rightarrow> 'w Relation \<Rightarrow>
    ('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "StrongSemantics_sepcon_on W R join X Y =
    StrongSemantics_sepcon (rel_on W R) (join_on W join) X Y"

definition StrongSemantics_wand_on ::
  "'w soft_type \<Rightarrow> 'w Relation \<Rightarrow>
    ('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "StrongSemantics_wand_on W R join X Y =
    W \<inter> StrongSemantics_wand (rel_on W R) (join_on W join) X Y"

lemma StrongSemantics_sepcon_on_UNIV [simp]:
  "StrongSemantics_sepcon_on UNIV R join X Y = StrongSemantics_sepcon R join X Y"
  unfolding StrongSemantics_sepcon_on_def by simp

lemma StrongSemantics_wand_on_UNIV [simp]:
  "StrongSemantics_wand_on UNIV R join X Y = StrongSemantics_wand R join X Y"
  unfolding StrongSemantics_wand_on_def by simp

lemma StrongSemantics_sepcon_on_subset:
  "StrongSemantics_sepcon_on W R join X Y \<subseteq> W"
proof
  fix m
  assume "m \<in> StrongSemantics_sepcon_on W R join X Y"
  then obtain m0 m1 m2 where "rel_on W R m0 m"
    unfolding StrongSemantics_sepcon_on_def StrongSemantics_sepcon_def by blast
  then show "m \<in> W" by simp
qed

lemma StrongSemantics_wand_on_subset:
  "StrongSemantics_wand_on W R join X Y \<subseteq> W"
  unfolding StrongSemantics_wand_on_def by (rule Int_lower1)

context StrongSemantics
begin

lemma sepcon_closed:
  assumes trans: "transp R"
  shows "upwards_closed_Kdenote
    (StrongSemantics_sepcon R join X Y)"
  unfolding upwards_closed_Kdenote_def StrongSemantics_sepcon_def
proof (rule allI, rule allI, rule impI, rule impI)
  fix n m
  assume nm: "R n m"
  assume "n \<in> {m. \<exists>m0 m1 m2. R m0 m \<and> join m1 m2 m0 \<and>
    m1 \<in> X \<and> m2 \<in> Y}"
  then obtain m0 m1 m2 where
      r0: "R m0 n" and j: "join m1 m2 m0" and x: "m1 \<in> X" and y: "m2 \<in> Y"
    by blast
  have r0m: "R m0 m"
    using trans r0 nm unfolding transp_def by blast
  show "m \<in> {m. \<exists>m0 m1 m2. R m0 m \<and> join m1 m2 m0 \<and>
    m1 \<in> X \<and> m2 \<in> Y}"
    using r0m j x y by blast
qed

lemma wand_closed:
  assumes trans: "transp R"
  shows "upwards_closed_Kdenote
    (StrongSemantics_wand R join X Y)"
  unfolding upwards_closed_Kdenote_def StrongSemantics_wand_def
proof (rule allI, rule allI, rule impI, rule impI)
  fix n m
  assume nm: "R n m"
  assume nw: "n \<in> {m. \<forall>m0 m1 m2. R m m0 \<longrightarrow> join m0 m1 m2 \<longrightarrow>
    m1 \<in> X \<longrightarrow> m2 \<in> Y}"
  show "m \<in> {m. \<forall>m0 m1 m2. R m m0 \<longrightarrow> join m0 m1 m2 \<longrightarrow>
    m1 \<in> X \<longrightarrow> m2 \<in> Y}"
  proof (simp only: mem_Collect_eq, rule allI, rule allI, rule allI,
      rule impI, rule impI, rule impI)
    fix m0 m1 m2
    assume mm0: "R m m0" and j: "join m0 m1 m2" and x: "m1 \<in> X"
    have nm0: "R n m0"
      using trans nm mm0 unfolding transp_def by blast
    show "m2 \<in> Y"
      using nw nm0 j x by simp
  qed
qed


end

lemma rel_on_transp:
  assumes "transp_on W R"
  shows "transp (rel_on W R)"
proof (unfold transp_def, intro allI impI)
  fix x y z
  assume xy: "rel_on W R x y" and yz: "rel_on W R y z"
  have "R x z"
    using assms xy yz unfolding transp_on_def by auto
  then show "rel_on W R x z" using xy yz by simp
qed

lemma sepcon_closed_on:
  assumes trans: "transp_on W R"
  shows "upwards_closed_Kdenote_on W R
    (StrongSemantics_sepcon_on W R join X Y)"
proof -
  show ?thesis
    unfolding upwards_closed_Kdenote_on_def
  proof (intro conjI allI impI)
    show "StrongSemantics_sepcon_on W R join X Y \<subseteq> W"
      by (rule StrongSemantics_sepcon_on_subset)
  next
    fix n m
    assume nm: "rel_on W R n m"
      and nsep: "n \<in> StrongSemantics_sepcon_on W R join X Y"
    obtain m0 m1 m2 where m0n: "rel_on W R m0 n"
      and j: "join_on W join m1 m2 m0"
      and x: "m1 \<in> X" and y: "m2 \<in> Y"
      using nsep unfolding StrongSemantics_sepcon_on_def
        StrongSemantics_sepcon_def by blast
    have m0m_raw: "R m0 m"
      using trans m0n nm unfolding transp_on_def by auto
    have m0m: "rel_on W R m0 m" using m0m_raw m0n nm by simp
    show "m \<in> StrongSemantics_sepcon_on W R join X Y"
      unfolding StrongSemantics_sepcon_on_def StrongSemantics_sepcon_def
      using m0m j x y by blast
  qed
qed

lemma wand_closed_on:
  assumes trans: "transp_on W R"
  shows "upwards_closed_Kdenote_on W R
    (StrongSemantics_wand_on W R join X Y)"
proof -
  show ?thesis
    unfolding upwards_closed_Kdenote_on_def
  proof (intro conjI allI impI)
    show "StrongSemantics_wand_on W R join X Y \<subseteq> W"
      by (rule StrongSemantics_wand_on_subset)
  next
    fix n m
    assume nm: "rel_on W R n m"
      and nw: "n \<in> StrongSemantics_wand_on W R join X Y"
    show "m \<in> StrongSemantics_wand_on W R join X Y"
      unfolding StrongSemantics_wand_on_def StrongSemantics_wand_def
    proof (intro IntI CollectI allI impI)
      show "m \<in> W" using nm by simp
    next
      fix m0 m1 m2
      assume mm0: "rel_on W R m m0" and j: "join_on W join m0 m1 m2"
        and x: "m1 \<in> X"
      have nm0_raw: "R n m0"
        using trans nm mm0 unfolding transp_on_def by auto
      have nm0: "rel_on W R n m0" using nm0_raw nm mm0 by simp
      show "m2 \<in> Y"
        using nw nm0 j x unfolding StrongSemantics_wand_on_def
          StrongSemantics_wand_def by auto
    qed
  qed
qed

definition StrongSemanticsMono_sepcon ::
  "'w Relation \<Rightarrow> ('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble" where
  "StrongSemanticsMono_sepcon R join X Y = StrongSemantics_sepcon R join X Y"

lemma StrongSemanticsMono_sepcon_valid:
  assumes trans: "transp_on W R"
  shows "valid_MonoEnsemble W R
    (StrongSemantics_sepcon_on W R join X Y)"
  using sepcon_closed_on[OF trans]
  unfolding valid_MonoEnsemble_def .

definition StrongSemanticsMono_wand ::
  "'w Relation \<Rightarrow> ('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble" where
  "StrongSemanticsMono_wand R join X Y = StrongSemantics_wand R join X Y"

lemma StrongSemanticsMono_wand_valid:
  assumes trans: "transp_on W R"
  shows "valid_MonoEnsemble W R
    (StrongSemantics_wand_on W R join X Y)"
  using wand_closed_on[OF trans]
  unfolding valid_MonoEnsemble_def .

end
