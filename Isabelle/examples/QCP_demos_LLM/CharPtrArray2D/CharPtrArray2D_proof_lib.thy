theory CharPtrArray2D_proof_lib imports CharPtrArray2D_goal begin

lemma row_bounds__loop_bounds:
  fixes rows :: "int list list" and n k :: int
  assumes inv: "\<forall>r. 0 \<le> r \<and> r < n \<longrightarrow>
    (0 < Zlength (Znth r rows []) \<and> Zlength (Znth r rows []) \<le> 100) \<and>
    Znth (Zlength (Znth r rows []) - 1) (Znth r rows []) 0 = 0"
    and lower: "0 \<le> k" and upper: "k < n"
  shows "(0 < Zlength (Znth k rows []) \<and> Zlength (Znth k rows []) \<le> 100) \<and>
    Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
proof -
  have guard: "0 \<le> k \<and> k < n" using lower upper by simp
  show ?thesis by (rule mp[OF spec[OF inv] guard])
qed

lemma nonzero_step__loop_bounds:
  fixes xs :: "int list" and i :: int
  assumes lower: "0 \<le> i" and upper: "i < Zlength xs"
    and last: "Znth (Zlength xs - 1) xs 0 = 0"
    and nonzero: "Znth i xs 0 \<noteq> 0"
  shows "i + 1 < Zlength xs"
proof (rule ccontr)
  assume step: "\<not> i + 1 < Zlength xs"
  have index: "i = Zlength xs - 1" using upper step by linarith
  show False using last nonzero unfolding index by simp
qed

lemma row_default_same__row_resources:
  fixes rows :: "int list list" and d :: "int list" and n k :: int
  assumes len: "Zlength rows = n" and lo: "0 \<le> k" and hi: "k < n"
  shows "Znth k rows d = Znth k rows []"
proof -
  have bound: "k < Zlength rows" using len hi by simp
  show ?thesis by (rule Znth_indep[OF lo bound])
qed

lemma char_row_reassemble__row_resources:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u"
    and merge: "DerivedNamesSig.derivable1
      (DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j slot row) missing) whole"
  shows "DerivedNamesSig.derivable1
    (DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j row missing) slot) whole"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def
  proof (intro allI impI)
    fix w
    assume source: "w \<in> DerivedNamesSig.sepcon j
      (DerivedNamesSig.sepcon j row missing) slot"
    then obtain a b c ab where J: "j a b ab" "j ab c w"
      and M: "a \<in> row" "b \<in> missing" "c \<in> slot"
      unfolding DerivedNamesSig.sepcon_def by blast
    obtain ac where K: "j a c ac" "j b ac w"
      using R.join_assoc[OF R.join_comm[OF J(1)] J(2)] by blast
    have rebuilt: "w \<in> DerivedNamesSig.sepcon j
      (DerivedNamesSig.sepcon j slot row) missing"
      using R.join_comm[OF K(1)] R.join_comm[OF K(2)] M
      unfolding DerivedNamesSig.sepcon_def by blast
    show "w \<in> whole" using merge rebuilt
      unfolding DerivedNamesSig.derivable1_def by blast
  qed
qed
end
