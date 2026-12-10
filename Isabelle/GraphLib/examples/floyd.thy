theory floyd
  imports Graph_Weight_Facts
begin

context Destruct1nPath
begin
context
  fixes gvalid :: "'g \<Rightarrow> bool" and g :: 'g and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option"
  assumes UD: "StepUniqueDirected pg gvalid" and G: "gvalid g"
    and LOOP: "\<And>u p. valid_epath g u p u \<Longrightarrow> Z_op_le (Some 0) (EdgeWeight.epath_weight weight g p)"
begin
interpretation W: EdgeWeight weight .
interpretation M: WeightedEPath_Operations pg pd weight .

theorem floyd_warshall_update_start:
  "M.min_value_weight_epath_in_vset g k v S d \<longleftrightarrow>
    M.min_value_weight_epath_in_vset g k v (\<lambda>x. S x \<or> x = k) d"
proof -
  let ?P = "\<lambda>p. is_epath_through_vset g k p v S"
  let ?Q = "\<lambda>p. is_epath_through_vset g k p v (\<lambda>x. S x \<or> x = k)"
  have INC: "\<And>p. ?P p \<Longrightarrow> ?Q p"
  proof -
    fix p assume P: "?P p"
    show "?Q p" by (rule is_epath_through_vset_subset[OF P]) auto
  qed
  have REF: "\<And>p. ?Q p \<Longrightarrow> \<exists>q. ?P q \<and> Z_op_le (W.epath_weight g q) (W.epath_weight g p)"
  proof -
    fix p assume P: "?Q p"
    consider (old) "?P p" | (split) a b c where
      "is_epath_through_vset g k a k S" "?P c"
      "is_epath_through_vset g k b k (\<lambda>x. S x \<or> x = k)" "p = a @ b @ c"
      using is_epath_through_vset_split[OF UD G P] by blast
    then show "\<exists>q. ?P q \<and> Z_op_le (W.epath_weight g q) (W.epath_weight g p)"
    proof cases
      case old then show ?thesis using Z_op_le_refl by blast
    next
      case (split a b c)
      note A = split(1) and C = split(2) and B = split(3) and EQ = split(4)
      have VA: "valid_epath g k a k" and VB: "valid_epath g k b k"
        using A B unfolding is_epath_through_vset_def by auto
      have LA: "Z_op_le (Some 0) (W.epath_weight g a)" by (rule LOOP[OF VA])
      have LB: "Z_op_le (Some 0) (W.epath_weight g b)" by (rule LOOP[OF VB])
      have LE: "Z_op_le (W.epath_weight g c) (W.epath_weight g p)"
        using Z_op_plus_mono[OF LA Z_op_plus_mono[OF LB Z_op_le_refl]]
        by (simp add: EQ W.epath_weight_app_assoc Z_op_plus_O_l)
      show ?thesis using C LE by blast
    qed
  qed
  have L: "\<forall>p. ?P p \<longrightarrow> (\<exists>q. ?Q q \<and> Z_op_le (W.epath_weight g q) (W.epath_weight g p))"
    using INC Z_op_le_refl by blast
  have R: "\<forall>q. ?Q q \<longrightarrow> (\<exists>p. ?P p \<and> Z_op_le (W.epath_weight g p) (W.epath_weight g q))"
    using REF by blast
  show ?thesis unfolding M.min_value_weight_epath_in_vset_def
    by (rule isabelle_Z_min_default_transport[where P="?P" and Q="?Q" and f="W.epath_weight g", OF L R])
qed

theorem floyd_warshall_update_end:
  "M.min_value_weight_epath_in_vset g u k S d \<longleftrightarrow>
    M.min_value_weight_epath_in_vset g u k (\<lambda>x. S x \<or> x = k) d"
proof -
  let ?P = "\<lambda>p. is_epath_through_vset g u p k S"
  let ?Q = "\<lambda>p. is_epath_through_vset g u p k (\<lambda>x. S x \<or> x = k)"
  have INC: "\<And>p. ?P p \<Longrightarrow> ?Q p"
  proof -
    fix p assume P: "?P p"
    show "?Q p" by (rule is_epath_through_vset_subset[OF P]) auto
  qed
  have REF: "\<And>p. ?Q p \<Longrightarrow> \<exists>q. ?P q \<and> Z_op_le (W.epath_weight g q) (W.epath_weight g p)"
  proof -
    fix p assume P: "?Q p"
    consider (old) "?P p" | (split) a b c where
      "?P a" "is_epath_through_vset g k c k S"
      "is_epath_through_vset g k b k (\<lambda>x. S x \<or> x = k)" "p = a @ b @ c"
      using is_epath_through_vset_split[OF UD G P] by blast
    then show "\<exists>q. ?P q \<and> Z_op_le (W.epath_weight g q) (W.epath_weight g p)"
    proof cases
      case old then show ?thesis using Z_op_le_refl by blast
    next
      case (split a b c)
      note A = split(1) and C = split(2) and B = split(3) and EQ = split(4)
      have VB: "valid_epath g k b k" and VC: "valid_epath g k c k"
        using B C unfolding is_epath_through_vset_def by auto
      have LB: "Z_op_le (Some 0) (W.epath_weight g b)" by (rule LOOP[OF VB])
      have LC: "Z_op_le (Some 0) (W.epath_weight g c)" by (rule LOOP[OF VC])
      have LE: "Z_op_le (W.epath_weight g a) (W.epath_weight g p)"
        using Z_op_plus_mono[OF Z_op_le_refl Z_op_plus_mono[OF LB LC]]
        by (simp add: EQ W.epath_weight_app_assoc Z_op_plus_O_l Z_op_plus_O_r)
      show ?thesis using A LE by blast
    qed
  qed
  have L: "\<forall>p. ?P p \<longrightarrow> (\<exists>q. ?Q q \<and> Z_op_le (W.epath_weight g q) (W.epath_weight g p))"
    using INC Z_op_le_refl by blast
  have R: "\<forall>q. ?Q q \<longrightarrow> (\<exists>p. ?P p \<and> Z_op_le (W.epath_weight g p) (W.epath_weight g q))"
    using REF by blast
  show ?thesis unfolding M.min_value_weight_epath_in_vset_def
    by (rule isabelle_Z_min_default_transport[where P="?P" and Q="?Q" and f="W.epath_weight g", OF L R])
qed

theorem floyd_warshall_step_spec:
  assumes A: "M.min_value_weight_epath_in_vset g u v S d_uvS"
    and B: "M.min_value_weight_epath_in_vset g u k S d_ukS"
    and C: "M.min_value_weight_epath_in_vset g k v S d_kvS"
  shows "M.min_value_weight_epath_in_vset g u v (\<lambda>x. S x \<or> x = k)
    (Z_op_min d_uvS (Z_op_plus d_ukS d_kvS))"
proof -
  let ?a = d_uvS and ?b = d_ukS and ?c = d_kvS
  let ?n = "Z_op_min ?a (Z_op_plus ?b ?c)"
  let ?P = "\<lambda>p. is_epath_through_vset g u p v (\<lambda>x. S x \<or> x = k)"
  have LA: "\<And>p. is_epath_through_vset g u p v S \<Longrightarrow> Z_op_le ?a (W.epath_weight g p)"
    and WA: "?a = None \<or> (\<exists>p. is_epath_through_vset g u p v S \<and> W.epath_weight g p = ?a)"
    using A unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast+
  have LB: "\<And>p. is_epath_through_vset g u p k S \<Longrightarrow> Z_op_le ?b (W.epath_weight g p)"
    and WB: "?b = None \<or> (\<exists>p. is_epath_through_vset g u p k S \<and> W.epath_weight g p = ?b)"
    using B unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast+
  have LC: "\<And>p. is_epath_through_vset g k p v S \<Longrightarrow> Z_op_le ?c (W.epath_weight g p)"
    and WC: "?c = None \<or> (\<exists>p. is_epath_through_vset g k p v S \<and> W.epath_weight g p = ?c)"
    using C unfolding M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff by blast+
  have LOWER: "\<forall>p. ?P p \<longrightarrow> Z_op_le ?n (W.epath_weight g p)"
  proof (intro allI impI)
    fix p assume P: "?P p"
    consider (old) "is_epath_through_vset g u p v S" | (split) a b c where
      "is_epath_through_vset g u a k S" "is_epath_through_vset g k c v S"
      "is_epath_through_vset g k b k (\<lambda>x. S x \<or> x = k)" "p = a @ b @ c"
      using is_epath_through_vset_split[OF UD G P] by blast
    then show "Z_op_le ?n (W.epath_weight g p)"
    proof cases
      case old show ?thesis by (rule Z_op_le_trans[OF Z_op_le_min_le_l LA[OF old]])
    next
      case (split a b c)
      have VB: "valid_epath g k b k" using split(3) unfolding is_epath_through_vset_def by blast
      have NB: "Z_op_le (Some 0) (W.epath_weight g b)" by (rule LOOP[OF VB])
      have INNER: "Z_op_le ?c (Z_op_plus (W.epath_weight g b) (W.epath_weight g c))"
        using Z_op_plus_mono[OF NB LC[OF split(2)]] by (simp add: Z_op_plus_O_l)
      have OUTER: "Z_op_le (Z_op_plus ?b ?c) (W.epath_weight g p)"
        using Z_op_plus_mono[OF LB[OF split(1)] INNER] by (simp add: split(4) W.epath_weight_app_assoc)
      show ?thesis by (rule Z_op_le_trans[OF Z_op_le_min_le_r OUTER])
    qed
  qed
  have WITNESS: "?n = None \<or> (\<exists>p. ?P p \<and> W.epath_weight g p = ?n)"
  proof (cases "?n = None")
    case True then show ?thesis by blast
  next
    case NN: False
    have SELECT: "?n = ?a \<or> ?n = Z_op_plus ?b ?c"
      by (cases ?a; cases "Z_op_plus ?b ?c") (auto simp: Z_op_min_def min_def)
    show ?thesis
    proof (cases "?n = ?a")
      case True
      have NA: "?a \<noteq> None" using NN True by metis
      obtain p where P: "is_epath_through_vset g u p v S" and E: "W.epath_weight g p = ?a" using WA NA by blast
      have NEW: "?P p" by (rule is_epath_through_vset_subset[OF P]) auto
      have EN: "W.epath_weight g p = ?n" using E True by metis
      show ?thesis using NEW EN by blast
    next
      case False
      then have SUM: "?n = Z_op_plus ?b ?c" using SELECT by blast
      have BC: "?b \<noteq> None \<and> ?c \<noteq> None" using NN SUM
        by (cases ?b; cases ?c) (auto simp: Z_op_plus_def)
      have NB: "?b \<noteq> None" and NC: "?c \<noteq> None" using BC by auto
      obtain p1 where P1: "is_epath_through_vset g u p1 k S" and E1: "W.epath_weight g p1 = ?b" using WB NB by blast
      obtain p2 where P2: "is_epath_through_vset g k p2 v S" and E2: "W.epath_weight g p2 = ?c" using WC NC by blast
      have NEW: "?P (p1 @ p2)" by (rule is_epath_through_vset_union[OF UD G P1 P2])
      have E: "W.epath_weight g (p1 @ p2) = ?n" using E1 E2 SUM by (simp add: W.epath_weight_app_assoc)
      show ?thesis using NEW E by blast
    qed
  qed
  show ?thesis using LOWER WITNESS
    by (simp only: M.min_value_weight_epath_in_vset_def isabelle_Z_min_default_iff)
qed

end
end

end
