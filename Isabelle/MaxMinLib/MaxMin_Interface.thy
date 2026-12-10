theory MaxMin_Interface
  imports MaxMin
begin

lemma Z_le_total: "(x::int) \<le> y \<or> y \<le> x"
  by (rule linear)

lemma max_n_in_range:
  fixes Q :: "int \<Rightarrow> bool"
  assumes "0 \<le> K" "\<exists>n. (0 \<le> n \<and> n \<le> K) \<and> Q n"
  shows "\<exists>m. Q m \<and> (0 \<le> m \<and> m \<le> K) \<and> (\<forall>k. (0 \<le> k \<and> k \<le> K) \<longrightarrow> Q k \<longrightarrow> k \<le> m)"
proof -
  let ?S = "{n. 0 \<le> n \<and> n \<le> K \<and> Q n}"
  have fin: "finite ?S" by (rule finite_subset[of _ "{0..K}"]) auto
  have ne: "?S \<noteq> {}" using assms by auto
  have mem: "Max ?S \<in> ?S" using Max_in[OF fin ne] .
  show ?thesis using mem Max_ge[OF fin] by blast
qed

lemma min_n_in_range:
  fixes Q :: "int \<Rightarrow> bool"
  assumes "0 \<le> K" "\<exists>n. (0 \<le> n \<and> n \<le> K) \<and> Q n"
  shows "\<exists>m. Q m \<and> (0 \<le> m \<and> m \<le> K) \<and> (\<forall>k. (0 \<le> k \<and> k \<le> K) \<longrightarrow> Q k \<longrightarrow> m \<le> k)"
proof -
  let ?S = "{n. 0 \<le> n \<and> n \<le> K \<and> Q n}"
  have fin: "finite ?S" by (rule finite_subset[of _ "{0..K}"]) auto
  have ne: "?S \<noteq> {}" using assms by auto
  have mem: "Min ?S \<in> ?S" using Min_in[OF fin ne] .
  show ?thesis using mem Min_le[OF fin] by blast
qed

lemma Zle_TotalOrder: "TotalOrder ((\<le>) :: int \<Rightarrow> _ \<Rightarrow> bool)"
  by unfold_locales auto

interpretation Zle_TotalOrder: TotalOrder "((\<le>) :: int \<Rightarrow> _ \<Rightarrow> bool)"
  by (rule Zle_TotalOrder)

lemma Nat_le_total: "(x::nat) \<le> y \<or> y \<le> x"
  by (rule linear)

lemma min_nonempty_exists:
  fixes f :: "'a \<Rightarrow> nat"
  assumes "\<exists>a. P a"
  shows "\<exists>b. MaxMin.min_value_of_subset (\<le>) P f b"
proof -
  let ?R = "\<lambda>n. \<exists>a. P a \<and> f a = n"
  have ex: "\<exists>n. ?R n" using assms by blast
  obtain a where a: "P a" "f a = (LEAST n. ?R n)"
    using LeastI_ex[OF ex] by blast
  have lower: "\<And>b. P b \<Longrightarrow> f a \<le> f b"
  proof -
    fix b
    assume "P b"
    then have "?R (f b)" by blast
    then have "(LEAST n. ?R n) \<le> f b" by (rule Least_le)
    then show "f a \<le> f b" using a(2) by simp
  qed
  show ?thesis
    unfolding MaxMin.min_value_of_subset_def
      MaxMin.min_object_of_subset_def using a lower by blast
qed

context includes maxmin_predicate_syntax
begin

lemma min_union_iff:
  fixes f :: "'a \<Rightarrow> nat"
  shows "MaxMin.min_value_of_subset (\<le>) (P \<union> Q) f \<approx>
    MaxMin.min_value_of_subset (\<le>)
      (MaxMin.min_value_of_subset (\<le>) P f \<union>
        MaxMin.min_value_of_subset (\<le>) Q f) id"
proof -
  let ?U = "P \<union> Q"
  let ?V = "MaxMin.min_value_of_subset (\<le>) P f \<union> MaxMin.min_value_of_subset (\<le>) Q f"
  have forward: "\<And>n. MaxMin.min_value_of_subset (\<le>) ?U f n \<Longrightarrow> MaxMin.min_value_of_subset (\<le>) ?V id n"
    unfolding MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def
      Sets.lift_union_def id_def by blast
  have backward: "\<And>n. MaxMin.min_value_of_subset (\<le>) ?V id n \<Longrightarrow> MaxMin.min_value_of_subset (\<le>) ?U f n"
  proof -
    fix n
    assume H: "MaxMin.min_value_of_subset (\<le>) ?V id n"
    have vn: "?V n" and least: "\<And>k. ?V k \<Longrightarrow> n \<le> k"
      using H unfolding MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def id_def
      by auto
    obtain a where a: "?U a" "f a = n"
      using vn unfolding Sets.lift_union_def MaxMin.min_value_of_subset_def
        MaxMin.min_object_of_subset_def by blast
    have bound: "\<And>b. ?U b \<Longrightarrow> n \<le> f b"
    proof -
      fix b
      assume B: "?U b"
      have "P b \<or> Q b" using B unfolding Sets.lift_union_def .
      then show "n \<le> f b"
      proof
        assume Pb: "P b"
        obtain k where k: "MaxMin.min_value_of_subset (\<le>) P f k"
          using min_nonempty_exists[where P=P and f=f] Pb by blast
        have nk: "n \<le> k"
          by (rule least) (use k in \<open>simp add: Sets.lift_union_def\<close>)
        have kb: "k \<le> f b"
          using k Pb unfolding MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def by blast
        show ?thesis by (rule order_trans[OF nk kb])
      next
        assume Qb: "Q b"
        obtain k where k: "MaxMin.min_value_of_subset (\<le>) Q f k"
          using min_nonempty_exists[where P=Q and f=f] Qb by blast
        have nk: "n \<le> k"
          by (rule least) (use k in \<open>simp add: Sets.lift_union_def\<close>)
        have kb: "k \<le> f b"
          using k Qb unfolding MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def by blast
        show ?thesis by (rule order_trans[OF nk kb])
      qed
    qed
    show "MaxMin.min_value_of_subset (\<le>) ?U f n"
      using a bound unfolding MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def by blast
  qed
  show ?thesis unfolding Sets.lift_equiv_def using forward backward by blast
qed

end

lemma NatLe_TotalOrder: "TotalOrder ((\<le>) :: nat \<Rightarrow> _ \<Rightarrow> bool)"
  by unfold_locales auto

interpretation NatLe_TotalOrder: TotalOrder "((\<le>) :: nat \<Rightarrow> _ \<Rightarrow> bool)"
  by (rule NatLe_TotalOrder)

definition Nat_op_le :: "nat option \<Rightarrow> nat option \<Rightarrow> bool" where
  "Nat_op_le x y \<longleftrightarrow> (case (x,y) of (Some a, Some b) \<Rightarrow> a \<le> b |
    (_,None) \<Rightarrow> True | (None,_) \<Rightarrow> False)"

definition Nat_op_plus :: "nat option \<Rightarrow> nat option \<Rightarrow> nat option" where
  "Nat_op_plus x y = (case (x,y) of (Some a,Some b) \<Rightarrow> Some (a+b) | _ \<Rightarrow> None)"

definition Nat_op_min :: "nat option \<Rightarrow> nat option \<Rightarrow> nat option" where
  "Nat_op_min x y = (case (x,y) of (Some a,Some b) \<Rightarrow> Some (min a b) |
    (Some a,None) \<Rightarrow> Some a | (None,Some b) \<Rightarrow> Some b | (None,None) \<Rightarrow> None)"

lemma Nat_op_le_refl: "Nat_op_le x x"
  unfolding Nat_op_le_def by (cases x) auto

lemma Nat_op_le_trans: "Nat_op_le x y \<Longrightarrow> Nat_op_le y z \<Longrightarrow> Nat_op_le x z"
  unfolding Nat_op_le_def by (cases x; cases y; cases z) auto

lemma Nat_op_le_antisym: "Nat_op_le x y \<Longrightarrow> Nat_op_le y x \<Longrightarrow> x = y"
  unfolding Nat_op_le_def by (cases x; cases y) auto

lemma Nat_op_le_total: "Nat_op_le x y \<or> Nat_op_le y x"
  unfolding Nat_op_le_def
  by (cases x; cases y) auto

lemma Nat_op_le_TotalOrder: "TotalOrder Nat_op_le"
  by unfold_locales
    (auto intro: Nat_op_le_refl Nat_op_le_trans Nat_op_le_antisym
      simp: Nat_op_le_def split: option.splits)

interpretation Nat_op_le_TotalOrder: TotalOrder Nat_op_le
  by (rule Nat_op_le_TotalOrder)

definition Z_op_le :: "int option \<Rightarrow> int option \<Rightarrow> bool" where
  "Z_op_le x y \<longleftrightarrow> (case (x,y) of (Some a, Some b) \<Rightarrow> a \<le> b |
    (_,None) \<Rightarrow> True | (None,_) \<Rightarrow> False)"

definition Z_op_plus :: "int option \<Rightarrow> int option \<Rightarrow> int option" where
  "Z_op_plus x y = (case (x,y) of (Some a,Some b) \<Rightarrow> Some (a+b) | _ \<Rightarrow> None)"

definition Z_op_min :: "int option \<Rightarrow> int option \<Rightarrow> int option" where
  "Z_op_min x y = (case (x,y) of (Some a,Some b) \<Rightarrow> Some (min a b) |
    (Some a,None) \<Rightarrow> Some a | (None,Some b) \<Rightarrow> Some b | (None,None) \<Rightarrow> None)"

lemma Z_op_le_refl: "Z_op_le x x"
  unfolding Z_op_le_def by (cases x) auto

lemma Z_op_le_trans: "Z_op_le x y \<Longrightarrow> Z_op_le y z \<Longrightarrow> Z_op_le x z"
  unfolding Z_op_le_def by (cases x; cases y; cases z) auto

lemma Z_op_le_antisym: "Z_op_le x y \<Longrightarrow> Z_op_le y x \<Longrightarrow> x = y"
  unfolding Z_op_le_def by (cases x; cases y) auto

lemma Z_op_le_total: "Z_op_le x y \<or> Z_op_le y x"
  unfolding Z_op_le_def
  by (cases x; cases y) auto

lemma Z_op_le_TotalOrder: "TotalOrder Z_op_le"
  by unfold_locales
    (auto intro: Z_op_le_refl Z_op_le_trans Z_op_le_antisym
      simp: Z_op_le_def split: option.splits)

interpretation Z_op_le_TotalOrder: TotalOrder Z_op_le
  by (rule Z_op_le_TotalOrder)

lemma Z_op_plus_mono:
  "Z_op_le x1 x2 \<Longrightarrow> Z_op_le y1 y2 \<Longrightarrow> Z_op_le (Z_op_plus x1 y1) (Z_op_plus x2 y2)"
  unfolding Z_op_le_def Z_op_plus_def
  by (cases x1; cases x2; cases y1; cases y2) auto

lemma Z_op_none_le_iff: "Z_op_le None x \<longleftrightarrow> x = None"
  unfolding Z_op_le_def by (cases x) auto

lemma Z_op_le_ge_cases: "Z_op_le x y \<or> Z_op_le y x"
  unfolding Z_op_le_def by (cases x; cases y) auto

lemma Z_op_plus_O_r: "Z_op_plus x (Some 0) = x"
  unfolding Z_op_plus_def by (cases x) auto

lemma Z_op_plus_O_l: "Z_op_plus (Some 0) x = x"
  unfolding Z_op_plus_def by (cases x) auto

lemma Z_op_plus_none_r: "Z_op_plus x None = None"
  unfolding Z_op_plus_def by (cases x) auto

lemma Z_op_plus_comm: "Z_op_plus x y = Z_op_plus y x"
  unfolding Z_op_plus_def by (cases x; cases y) (auto simp: add.commute)

lemma Z_op_plus_assoc: "Z_op_plus x (Z_op_plus y z) = Z_op_plus (Z_op_plus x y) z"
  unfolding Z_op_plus_def by (cases x; cases y; cases z) (auto simp: add.assoc)

lemma Z_op_min_none_r: "Z_op_min x None = x"
  unfolding Z_op_min_def by (cases x) auto

lemma Z_op_min_le_l: "Z_op_min None x = x"
  unfolding Z_op_min_def by (cases x) auto

lemma Z_op_le_none_r: "Z_op_le x None"
  unfolding Z_op_le_def by (cases x) auto

lemma Z_op_le_min_l: "Z_op_le x y \<Longrightarrow> Z_op_min x y = x"
  unfolding Z_op_le_def Z_op_min_def by (cases x; cases y) auto

lemma Z_op_le_min_r: "Z_op_le y x \<Longrightarrow> Z_op_min x y = y"
  unfolding Z_op_le_def Z_op_min_def by (cases x; cases y) auto

lemma Z_op_le_min_imply: "Z_op_le x y \<Longrightarrow> Z_op_le x z \<Longrightarrow> Z_op_le x (Z_op_min y z)"
  unfolding Z_op_le_def Z_op_min_def by (cases x; cases y; cases z) auto

lemma Z_op_le_min_le_l: "Z_op_le (Z_op_min x y) x"
  unfolding Z_op_le_def Z_op_min_def by (cases x; cases y) auto

lemma Z_op_le_min_le_r: "Z_op_le (Z_op_min x y) y"
  unfolding Z_op_le_def Z_op_min_def by (cases x; cases y) auto

theorem Z_op_finite_min:
  fixes f :: "'a \<Rightarrow> int option"
  assumes "x \<in> set xs" "P x" "\<forall>y. P y \<longrightarrow> y \<in> set xs"
  shows "\<exists>m. MaxMin.min_object_of_subset Z_op_le P f m"
proof -
  have finite_exists: "\<And>S. finite S \<Longrightarrow> S \<noteq> {} \<Longrightarrow>
      \<exists>m\<in>S. \<forall>y\<in>S. Z_op_le (f m) (f y)"
  proof -
    fix S :: "'a set"
    assume "finite S"
    then show "S \<noteq> {} \<Longrightarrow> \<exists>m\<in>S. \<forall>y\<in>S. Z_op_le (f m) (f y)"
    proof (induction S rule: finite_induct)
      case empty
      then show ?case by simp
    next
      case (insert a S)
      show ?case
      proof (cases "S = {}")
        case True
        then show ?thesis using Z_op_le_refl by auto
      next
        case False
        obtain m where m: "m \<in> S" "\<forall>y\<in>S. Z_op_le (f m) (f y)"
          using insert.IH[OF False] by blast
        show ?thesis
        proof (cases "Z_op_le (f a) (f m)")
          case True
          have "\<forall>y\<in>insert a S. Z_op_le (f a) (f y)"
            using True m(2) Z_op_le_refl
            by (blast intro: Z_op_le_trans)
          then show ?thesis by blast
        next
          case False
          have ma: "Z_op_le (f m) (f a)"
            using Z_op_le_ge_cases[of "f a" "f m"] False by blast
          show ?thesis using m ma by blast
        qed
      qed
    qed
  qed
  have fin: "finite {a. P a}"
    by (rule finite_subset[of _ "set xs"]) (use assms(3) in auto)
  have ne: "{a. P a} \<noteq> {}" using assms(2) by auto
  show ?thesis using finite_exists[OF fin ne]
    unfolding MaxMin.min_object_of_subset_def by blast
qed

end
