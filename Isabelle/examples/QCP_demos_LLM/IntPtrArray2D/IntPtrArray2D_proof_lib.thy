theory IntPtrArray2D_proof_lib imports IntPtrArray2D_goal begin

lemma quotient_bounds__pointer_grid:
  fixes s c :: int
  assumes S: "0 < s" and C: "1 \<le> c"
  shows "0 \<le> zquot (s - 1) c \<and> zquot (s - 1) c + 1 \<le> s"
proof -
  have N: "0 \<le> s - 1" using S by linarith
  have CP: "0 < c" using C by linarith
  have Q: "zquot (s - 1) c = (s - 1) div c"
    by (rule Coqlib.zquot_pos_pos[OF N CP])
  have L: "0 \<le> (s - 1) div c"
    using N CP by (simp add: pos_imp_zdiv_nonneg_iff)
  have U: "(s - 1) div c \<le> s - 1"
  proof (cases "s - 1 = 0")
    case True then show ?thesis by simp
  next
    case False
    have "0 < s - 1" using N False by linarith
    then show ?thesis by (rule int_div_le_self)
  qed
  show ?thesis using L U Q by linarith
qed

lemma cell_value_bounds__pointer_grid:
  fixes rows :: "int list list" and d :: "int list"
    and nr nc i j :: int
  assumes len: "Zlength rows = nr"
    and i: "0 \<le> i" "i < nr"
    and j: "0 \<le> j" "j < nc"
    and bounds: "\<forall>r c. (((0 \<le> r \<and> r < nr) \<and> 0 \<le> c) \<and> c < nc) \<longrightarrow>
      0 \<le> Znth c (Znth r rows d) 0 \<and> Znth c (Znth r rows d) 0 \<le> 1"
  shows "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
proof -
  have in_range: "nat i < length rows"
    using len i unfolding Zlength_def by linarith
  have row: "Znth i rows d = Znth i rows []"
    using in_range unfolding Positional.Znth_def by simp
  have "0 \<le> Znth j (Znth i rows d) 0 \<and> Znth j (Znth i rows d) 0 \<le> 1"
    using bounds[THEN spec, where x=i, THEN spec, where x=j] i j by simp
  then show ?thesis unfolding row .
qed

lemma rotate_sep__pointer_grid:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j A B) C \<subseteq>
    DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j B C) A"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  show ?thesis
  proof
    fix m assume "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j A B) C"
    then obtain a b c ab where J: "j a b ab" "j ab c m"
      and M: "a \<in> A" "b \<in> B" "c \<in> C"
      unfolding DerivedNamesSig.sepcon_def by blast
    obtain bc where K: "j b c bc" "j a bc m"
      using R.join_assoc[OF J(1) J(2)] by blast
    show "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j B C) A"
      unfolding DerivedNamesSig.sepcon_def using K(1) R.join_comm[OF K(2)] M by blast
  qed
qed
end
