theory P047_1582D_vupsen_pupsen_and_0_proof_lib imports P047_1582D_vupsen_pupsen_and_0_goal begin

lemma sep_comm__solver_arrays:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P Q =
   DerivedNamesSig.sepcon FunAssertion.SL.join Q P"
  unfolding DerivedNamesSig.sepcon_def
  by (rule set_eqI; auto intro: FunAssertion.SL.join_comm)

lemma sep_assoc__solver_arrays:
  "DerivedNamesSig.sepcon FunAssertion.SL.join
     (DerivedNamesSig.sepcon FunAssertion.SL.join P Q) R =
   DerivedNamesSig.sepcon FunAssertion.SL.join P
     (DerivedNamesSig.sepcon FunAssertion.SL.join Q R)"
proof (rule set_eqI)
  fix m
  show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
     (DerivedNamesSig.sepcon FunAssertion.SL.join P Q) R \<longleftrightarrow>
    m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P
     (DerivedNamesSig.sepcon FunAssertion.SL.join Q R)"
  proof
    assume h: "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
     (DerivedNamesSig.sepcon FunAssertion.SL.join P Q) R"
    obtain a b c ab where j1: "FunAssertion.SL.join a b ab"
      and j2: "FunAssertion.SL.join ab c m"
      and p: "a \<in> P" and q: "b \<in> Q" and r: "c \<in> R"
      using h unfolding DerivedNamesSig.sepcon_def by blast
    obtain bc where "FunAssertion.SL.join b c bc"
      "FunAssertion.SL.join a bc m"
      using FunAssertion.SL.join_assoc[OF j1 j2] by blast
    then show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P
      (DerivedNamesSig.sepcon FunAssertion.SL.join Q R)"
      using p q r unfolding DerivedNamesSig.sepcon_def by blast
  next
    assume h: "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P
     (DerivedNamesSig.sepcon FunAssertion.SL.join Q R)"
    obtain a b c bc where j1: "FunAssertion.SL.join b c bc"
      and j2: "FunAssertion.SL.join a bc m"
      and p: "a \<in> P" and q: "b \<in> Q" and r: "c \<in> R"
      using h unfolding DerivedNamesSig.sepcon_def by blast
    have j3: "FunAssertion.SL.join c b bc"
      by (rule FunAssertion.SL.join_comm[OF j1])
    have j4: "FunAssertion.SL.join bc a m"
      by (rule FunAssertion.SL.join_comm[OF j2])
    obtain ba where ba: "FunAssertion.SL.join b a ba"
      and cb: "FunAssertion.SL.join c ba m"
      using FunAssertion.SL.join_assoc[OF j3 j4] by blast
    have ab: "FunAssertion.SL.join a b ba"
      by (rule FunAssertion.SL.join_comm[OF ba])
    have out: "FunAssertion.SL.join ba c m"
      by (rule FunAssertion.SL.join_comm[OF cb])
    show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.sepcon FunAssertion.SL.join P Q) R"
      using ab out p q r unfolding DerivedNamesSig.sepcon_def by blast
  qed
qed

lemma sep_left_comm__solver_arrays:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P
     (DerivedNamesSig.sepcon FunAssertion.SL.join Q R) =
   DerivedNamesSig.sepcon FunAssertion.SL.join Q
     (DerivedNamesSig.sepcon FunAssertion.SL.join P R)"
  by (simp only: sep_assoc__solver_arrays[symmetric]
      sep_comm__solver_arrays[of P Q])

lemma sep_emp__solver_arrays:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) = P"
proof (rule set_eqI)
  fix m
  show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) \<longleftrightarrow> m \<in> P"
  proof
    assume "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
    then obtain a b where "FunAssertion.SL.join a b m" "a \<in> P"
      "FunAssertion.SL.is_unit b"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
    then show "m \<in> P" using FunAssertion.SL.unit_spec by blast
  next
    assume p: "m \<in> P"
    obtain u where "FunAssertion.SL.is_unit u" "FunAssertion.SL.join m u m"
      using FunAssertion.SL.unit_join by blast
    then show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P
      (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
      using p unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
  qed
qed

lemma emp_sep__solver_arrays:
  "DerivedNamesSig.sepcon FunAssertion.SL.join
    (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
  by (simp only: sep_comm__solver_arrays[of _ P] sep_emp__solver_arrays)

lemma first_three__solver_arrays:
  fixes xs :: "int list"
  assumes "3 \<le> Zlength xs"
  shows "sublist 0 3 xs = [Znth 0 xs 0, Znth 1 xs 0, Znth 2 xs 0]"
proof -
  have s1: "sublist 0 3 xs = sublist 0 1 xs @ sublist 1 3 xs"
    by (rule sublist_split; use assms in linarith)
  have s2: "sublist 1 3 xs = sublist 1 2 xs @ sublist 2 3 xs"
    by (rule sublist_split; use assms in linarith)
  have h0: "0 < Zlength xs" and h1: "1 < Zlength xs" and h2: "2 < Zlength xs"
    using assms by linarith+
  have p0: "sublist 0 1 xs = [Znth 0 xs 0]"
    using sublist_single[where n="0" and xs=xs and d="0::int"] h0 by simp
  have p1: "sublist 1 2 xs = [Znth 1 xs 0]"
    using sublist_single[where n="1" and xs=xs and d="0::int"] h1 by simp
  have p2: "sublist 2 3 xs = [Znth 2 xs 0]"
    using sublist_single[where n="2" and xs=xs and d="0::int"] h2 by simp
  show ?thesis by (simp only: s1 s2 p0 p1 p2 append_Cons append_Nil)
qed

lemma odd_rem__solver_arrays:
  fixes n :: int
  assumes "0 \<le> n" "zrem n 2 \<noteq> 0"
  shows "zrem n 2 = zrem 3 2"
proof -
  have r: "zrem n 2 = n mod 2"
    using assms(1) unfolding zrem_def signed_modulo_int_def
    by (auto simp: abs_of_nonneg zsgn_def split: if_splits)
  have three: "zrem (3::int) 2 = 1"
    by (simp add: zrem_def signed_modulo_int_def zsgn_def)
  show ?thesis using assms(2) r three by presburger
qed

lemma budget__solver_arrays:
  "zquot ((10000::int)*3) 3 = 10000"
  by (simp add: zquot_pos_pos)

lemma none_tail__solver_arrays:
  assumes "\<And>x i. F x i None = U x i"
  shows "CommonAssertion.SimpleC_Store_Operations.store_array_rec j u F
     x lo hi (replicate k None) =
   CommonAssertion.SimpleC_Store_Operations.store_undef_array_rec j u U x lo hi k"
  by (induction k arbitrary: lo;
      simp add: assms CommonAssertion.SimpleC_Store_Operations.store_array_rec.simps
        CommonAssertion.SimpleC_Store_Operations.store_undef_array_rec.simps
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)

lemma reverse_pair_emp__scalar_contract:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and u :: "'m \<Rightarrow> bool"
  assumes comm: "\<And>x y z. j x y z \<Longrightarrow> j y x z"
    and units: "\<forall>n. \<exists>e. u e \<and> j n e n"
    and src: "m \<in> DerivedNamesSig.sepcon j A B"
  shows "m \<in> DerivedNamesSig.sepcon j B
    (DerivedNamesSig.sepcon j A (DerivedNamesSig.emp u))"
proof -
  obtain x y where xy: "j x y m" "x \<in> A" "y \<in> B"
    using src unfolding DerivedNamesSig.sepcon_def by auto
  obtain e where e: "u e" "j x e x" using units by blast
  have yx: "j y x m" by (rule comm[OF xy(1)])
  show ?thesis
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
    using xy e yx by auto
qed

lemma rem_mod__scalar_contract:
  fixes a b :: int
  assumes "0 \<le> a" "0 < b"
  shows "zrem a b = a mod b"
  using assms unfolding zrem_def signed_modulo_int_def
  by (cases "a = 0") (auto simp: sgn_if)
end
