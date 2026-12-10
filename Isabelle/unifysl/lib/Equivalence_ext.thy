theory Equivalence_ext
  imports "./RelationPairs_ext"
begin

text \<open>
  Rocq: Rocq/unifysl/lib/Equivalence_ext.v
  Rocq SHA-256: C05180F9D763D75195A571D9B48A9D1BB4C2547FD32E4D89A8ED16714D5C7C89
  Lean: Lean/unifysl/Unifysl/Lib/Equivalence_ext.lean
  Lean SHA-256: 928A73D502F3AE3E0297BC350646CFBDCCC9A5FF0695FC5FB3609740725D2FE9
  Rocq's bundled Equivalence instance is represented by the conjunction of
  its three observable laws; no global HOL class instance is installed.
\<close>

definition Equivalence :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "Equivalence R \<longleftrightarrow> Reflexive R \<and> Symmetric R \<and> Transitive R"

lemma list_Reflexive:
  "Equivalence R \<Longrightarrow> Reflexive (list_all2 R)"
proof -
  assume h: "Equivalence R"
  have rr: "\<And>x. R x x"
    using h unfolding Equivalence_def Reflexive_def by auto
  show "Reflexive (list_all2 R)"
    unfolding Reflexive_def
  proof
    fix xs
    show "list_all2 R xs xs"
      by (induction xs) (auto intro: rr)
  qed
qed

lemma list_Symmetric:
  "Equivalence R \<Longrightarrow> Symmetric (list_all2 R)"
proof -
  assume h: "Equivalence R"
  have rs: "\<And>x y. R x y \<Longrightarrow> R y x"
    using h unfolding Equivalence_def Symmetric_def by auto
  show "Symmetric (list_all2 R)"
    unfolding Symmetric_def
  proof (intro allI impI)
    fix xs ys
    assume "list_all2 R xs ys"
    then show "list_all2 R ys xs"
      by induction (auto intro: rs)
  qed
qed

lemma list_Transitive:
  "Equivalence R \<Longrightarrow> Transitive (list_all2 R)"
proof -
  assume h: "Equivalence R"
  have rt: "\<And>x y z. R x y \<Longrightarrow> R y z \<Longrightarrow> R x z"
    using h unfolding Equivalence_def Transitive_def by auto
  show "Transitive (list_all2 R)"
    unfolding Transitive_def
  proof (intro allI impI)
    fix xs ys zs
    assume hxy: "list_all2 R xs ys" and hyz: "list_all2 R ys zs"
    from hxy hyz show "list_all2 R xs zs"
    proof (induction xs arbitrary: ys zs)
      case Nil
      then show ?case by (cases ys; cases zs) auto
    next
      case (Cons x xs)
      then obtain y ys' where ys: "ys = y # ys'" "R x y" "list_all2 R xs ys'"
        by (cases ys) auto
      from Cons.prems(2) ys(1) obtain z zs' where zs:
        "zs = z # zs'" "R y z" "list_all2 R ys' zs'"
        by (cases zs) auto
      have "R x z" using ys(2) zs(2) by (rule rt)
      moreover have "list_all2 R xs zs'"
        using Cons.IH[OF ys(3) zs(3)] .
      ultimately show ?case unfolding zs(1) by simp
    qed
  qed
qed

lemma list_Equivalence:
  "Equivalence R \<Longrightarrow> Equivalence (list_all2 R)"
  by (metis Equivalence_def list_Reflexive list_Symmetric list_Transitive)

lemma resp_Reflexive:
  "Reflexive R \<Longrightarrow> Reflexive (respectful_relation f R)"
  unfolding Reflexive_def respectful_relation_def by auto

lemma resp_Symmetric:
  "Symmetric R \<Longrightarrow> Symmetric (respectful_relation f R)"
  unfolding Symmetric_def respectful_relation_def by auto

lemma resp_Transitive:
  "Transitive R \<Longrightarrow> Transitive (respectful_relation f R)"
  unfolding Transitive_def respectful_relation_def by auto

lemma resp_Equivalence:
  "Equivalence R \<Longrightarrow> Equivalence (respectful_relation f R)"
  unfolding Equivalence_def
  by (auto intro: resp_Reflexive resp_Symmetric resp_Transitive)

end
