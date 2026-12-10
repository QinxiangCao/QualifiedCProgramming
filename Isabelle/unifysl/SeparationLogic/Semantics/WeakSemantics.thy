theory WeakSemantics
  imports "../Model/OrderedSA"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/Semantics/WeakSemantics.v
  Rocq SHA-256: D5D774E8276EF79C6A70AA1CDB7447FA6FE8336DD07D1E66D850270B90F14F87
  Lean: Lean/unifysl/Unifysl/SeparationLogic/Semantics/WeakSemantics.lean
  Lean SHA-256: CB98422CE11E320ED5D748230AF3D6330B9DD359FA1CCF6882FAEF7C8E54C8C9

  The wand argument order is exactly Rocq's join m m1 m2.
\<close>

definition WeakSemantics_sepcon ::
  "('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> 'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "WeakSemantics_sepcon join X Y =
    {m. \<exists>m1 m2. join m1 m2 m \<and> m1 \<in> X \<and> m2 \<in> Y}"

definition WeakSemantics_wand ::
  "('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> 'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "WeakSemantics_wand join X Y =
    {m. \<forall>m1 m2. join m m1 m2 \<longrightarrow> m1 \<in> X \<longrightarrow> m2 \<in> Y}"

locale WeakSemantics = Join join
  for join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"
begin

definition sepcon :: "'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "sepcon = WeakSemantics_sepcon join"

definition wand :: "'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "wand = WeakSemantics_wand join"

end

definition WeakSemantics_sepcon_on ::
  "'w soft_type \<Rightarrow> ('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "WeakSemantics_sepcon_on W join X Y =
    WeakSemantics_sepcon (join_on W join) X Y"

definition WeakSemantics_wand_on ::
  "'w soft_type \<Rightarrow> ('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "WeakSemantics_wand_on W join X Y =
    W \<inter> WeakSemantics_wand (join_on W join) X Y"

lemma WeakSemantics_sepcon_on_iff [simp]:
  "m \<in> WeakSemantics_sepcon_on W join X Y \<longleftrightarrow>
    (\<exists>m1 m2. join_on W join m1 m2 m \<and> m1 \<in> X \<and> m2 \<in> Y)"
  unfolding WeakSemantics_sepcon_on_def WeakSemantics_sepcon_def by simp

lemma WeakSemantics_wand_on_iff [simp]:
  "m \<in> WeakSemantics_wand_on W join X Y \<longleftrightarrow>
    m \<in> W \<and> (\<forall>m1 m2. join_on W join m m1 m2 \<longrightarrow>
      m1 \<in> X \<longrightarrow> m2 \<in> Y)"
  unfolding WeakSemantics_wand_on_def WeakSemantics_wand_def by simp

lemma WeakSemantics_sepcon_on_UNIV [simp]:
  "WeakSemantics_sepcon_on UNIV join X Y = WeakSemantics_sepcon join X Y"
  unfolding WeakSemantics_sepcon_on_def by simp

lemma WeakSemantics_wand_on_UNIV [simp]:
  "WeakSemantics_wand_on UNIV join X Y = WeakSemantics_wand join X Y"
  unfolding WeakSemantics_wand_on_def by simp

locale WeakSemantics_Relation = Relation R + WeakSemantics join
  for R :: "'w Relation"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"

context WeakSemantics_Relation
begin

lemma sepcon_closed:
  assumes U: "UpwardsClosedSeparationAlgebra R join"
    and X: "upwards_closed_Kdenote X"
    and Y: "upwards_closed_Kdenote Y"
  shows "upwards_closed_Kdenote (WeakSemantics_sepcon join X Y)"
proof -
  interpret U: UpwardsClosedSeparationAlgebra R join by fact
  show ?thesis
    unfolding upwards_closed_Kdenote_def
  proof (rule allI)
    fix n
    show "\<forall>m. R n m \<longrightarrow> n \<in> WeakSemantics_sepcon join X Y \<longrightarrow>
      m \<in> WeakSemantics_sepcon join X Y"
    proof (rule allI)
      fix m
      show "R n m \<longrightarrow> n \<in> WeakSemantics_sepcon join X Y \<longrightarrow>
        m \<in> WeakSemantics_sepcon join X Y"
      proof (rule impI)
        assume nm: "R n m"
        show "n \<in> WeakSemantics_sepcon join X Y \<longrightarrow>
          m \<in> WeakSemantics_sepcon join X Y"
        proof (rule impI)
          assume nmem: "n \<in> WeakSemantics_sepcon join X Y"
          obtain n1 n2 where
              j: "join n1 n2 n" and nx: "n1 \<in> X" and ny: "n2 \<in> Y"
            using nmem unfolding WeakSemantics_sepcon_def by blast
          obtain m1 m2 where
              jm: "join m1 m2 m" and r1: "R n1 m1" and r2: "R n2 m2"
            using U.join_Korder_up[OF j nm] by blast
          have mx: "m1 \<in> X"
            using X r1 nx unfolding upwards_closed_Kdenote_def by blast
          have my: "m2 \<in> Y"
            using Y r2 ny unfolding upwards_closed_Kdenote_def by blast
          show "m \<in> WeakSemantics_sepcon join X Y"
            unfolding WeakSemantics_sepcon_def
          proof (simp only: mem_Collect_eq, rule exI[where x=m1],
              rule exI[where x=m2], rule conjI)
            show "join m1 m2 m" by (rule jm)
            show "m1 \<in> X \<and> m2 \<in> Y" by (rule conjI[OF mx my])
          qed
        qed
      qed
    qed
  qed
qed

lemma wand_closed:
  assumes refl: "reflp R"
    and D: "DownwardsClosedSeparationAlgebra R join"
    and X: "upwards_closed_Kdenote X"
    and Y: "upwards_closed_Kdenote Y"
  shows "upwards_closed_Kdenote (WeakSemantics_wand join X Y)"
proof -
  interpret D: DownwardsClosedSeparationAlgebra R join by fact
  show ?thesis
    unfolding upwards_closed_Kdenote_def
  proof (rule allI)
    fix n
    show "\<forall>m. R n m \<longrightarrow> n \<in> WeakSemantics_wand join X Y \<longrightarrow>
      m \<in> WeakSemantics_wand join X Y"
    proof (rule allI)
      fix m
      show "R n m \<longrightarrow> n \<in> WeakSemantics_wand join X Y \<longrightarrow>
        m \<in> WeakSemantics_wand join X Y"
      proof (rule impI)
        assume nm: "R n m"
        show "n \<in> WeakSemantics_wand join X Y \<longrightarrow>
          m \<in> WeakSemantics_wand join X Y"
        proof (rule impI)
          assume nw: "n \<in> WeakSemantics_wand join X Y"
          show "m \<in> WeakSemantics_wand join X Y"
            unfolding WeakSemantics_wand_def
          proof (simp only: mem_Collect_eq, rule allI)
            fix m1
            show "\<forall>m2. join m m1 m2 \<longrightarrow> m1 \<in> X \<longrightarrow> m2 \<in> Y"
            proof (rule allI)
              fix m2
              show "join m m1 m2 \<longrightarrow> m1 \<in> X \<longrightarrow> m2 \<in> Y"
              proof (rule impI)
                assume j: "join m m1 m2"
                show "m1 \<in> X \<longrightarrow> m2 \<in> Y"
                proof (rule impI)
                  assume x: "m1 \<in> X"
                  have rr: "R m1 m1"
                    using refl unfolding reflp_def by blast
                  obtain n2 where jn: "join n m1 n2" and n2m2: "R n2 m2"
                    using D.join_Korder_down[OF j nm rr] by blast
                  have n2y: "n2 \<in> Y"
                    using nw jn x unfolding WeakSemantics_wand_def by blast
                  show "m2 \<in> Y"
                    using Y n2m2 n2y unfolding upwards_closed_Kdenote_def by blast
                qed
              qed
            qed
          qed
        qed
      qed
    qed
  qed
qed

end

lemma sepcon_on_subset:
  "WeakSemantics_sepcon_on W join X Y \<subseteq> W"
  by auto

lemma wand_on_subset:
  "WeakSemantics_wand_on W join X Y \<subseteq> W"
  by auto

lemma sepcon_closed_on:
  assumes U: "UpwardsClosedSeparationAlgebra_on W R join"
    and X: "upwards_closed_Kdenote_on W R X"
    and Y: "upwards_closed_Kdenote_on W R Y"
  shows "upwards_closed_Kdenote_on W R
    (WeakSemantics_sepcon_on W join X Y)"
proof -
  interpret U: UpwardsClosedSeparationAlgebra_on W R join by fact
  show ?thesis
    unfolding upwards_closed_Kdenote_on_def
  proof (intro conjI allI impI)
    show "WeakSemantics_sepcon_on W join X Y \<subseteq> W"
      by (rule sepcon_on_subset)
  next
    fix n m
    assume nm: "rel_on W R n m"
      and nsep: "n \<in> WeakSemantics_sepcon_on W join X Y"
    obtain n1 n2 where jn: "join_on W join n1 n2 n"
      and n1x: "n1 \<in> X" and n2y: "n2 \<in> Y"
      using nsep by auto
    obtain m1 m2 where jm: "join_on W join m1 m2 m"
      and n1m1: "rel_on W R n1 m1" and n2m2: "rel_on W R n2 m2"
      using U.join_Korder_up[OF jn nm] by blast
    have m1x: "m1 \<in> X"
      using X n1m1 n1x unfolding upwards_closed_Kdenote_on_def by blast
    have m2y: "m2 \<in> Y"
      using Y n2m2 n2y unfolding upwards_closed_Kdenote_on_def by blast
    show "m \<in> WeakSemantics_sepcon_on W join X Y"
      using jm m1x m2y by auto
  qed
qed

lemma wand_closed_on:
  assumes refl_on: "reflp_on W R"
    and D: "DownwardsClosedSeparationAlgebra_on W R join"
    and X: "upwards_closed_Kdenote_on W R X"
    and Y: "upwards_closed_Kdenote_on W R Y"
  shows "upwards_closed_Kdenote_on W R
    (WeakSemantics_wand_on W join X Y)"
proof -
  interpret D: DownwardsClosedSeparationAlgebra_on W R join by fact
  show ?thesis
    unfolding upwards_closed_Kdenote_on_def
  proof (intro conjI allI impI)
    show "WeakSemantics_wand_on W join X Y \<subseteq> W"
      by (rule wand_on_subset)
  next
    fix n m
    assume nm: "rel_on W R n m"
      and nw: "n \<in> WeakSemantics_wand_on W join X Y"
    show "m \<in> WeakSemantics_wand_on W join X Y"
      unfolding WeakSemantics_wand_on_iff
    proof (intro conjI allI impI)
      show "m \<in> W" using nm by simp
    next
      fix m1 m2
      assume j: "join_on W join m m1 m2" and x: "m1 \<in> X"
      have m1w: "m1 \<in> W" using j by simp
      have m1m1: "rel_on W R m1 m1"
        using refl_on m1w unfolding reflp_on_def by simp
      obtain n2 where jn: "join_on W join n m1 n2"
        and n2m2: "rel_on W R n2 m2"
        using D.join_Korder_down[OF j nm m1m1] by blast
      have n2y: "n2 \<in> Y" using nw jn x by auto
      show "m2 \<in> Y"
        using Y n2m2 n2y unfolding upwards_closed_Kdenote_on_def by blast
    qed
  qed
qed

definition WeakSemanticsMono_sepcon ::
  "'w Relation \<Rightarrow> ('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble" where
  "WeakSemanticsMono_sepcon R join X Y = WeakSemantics_sepcon join X Y"

lemma WeakSemanticsMono_sepcon_valid:
  assumes U: "UpwardsClosedSeparationAlgebra_on W R join"
    and X: "valid_MonoEnsemble W R X"
    and Y: "valid_MonoEnsemble W R Y"
  shows "valid_MonoEnsemble W R (WeakSemantics_sepcon_on W join X Y)"
proof -
  have X': "upwards_closed_Kdenote_on W R X"
    using X unfolding valid_MonoEnsemble_def .
  have Y': "upwards_closed_Kdenote_on W R Y"
    using Y unfolding valid_MonoEnsemble_def .
  show ?thesis
    unfolding valid_MonoEnsemble_def
    by (rule sepcon_closed_on[OF U X' Y'])
qed

definition WeakSemanticsMono_wand ::
  "'w Relation \<Rightarrow> ('w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble" where
  "WeakSemanticsMono_wand R join X Y = WeakSemantics_wand join X Y"

lemma WeakSemanticsMono_wand_valid:
  assumes refl_on: "reflp_on W R"
    and D: "DownwardsClosedSeparationAlgebra_on W R join"
    and X: "valid_MonoEnsemble W R X"
    and Y: "valid_MonoEnsemble W R Y"
  shows "valid_MonoEnsemble W R (WeakSemantics_wand_on W join X Y)"
proof -
  have X': "upwards_closed_Kdenote_on W R X"
    using X unfolding valid_MonoEnsemble_def .
  have Y': "upwards_closed_Kdenote_on W R Y"
    using Y unfolding valid_MonoEnsemble_def .
  show ?thesis
    unfolding valid_MonoEnsemble_def
    by (rule wand_closed_on[OF refl_on D X' Y'])
qed

end
