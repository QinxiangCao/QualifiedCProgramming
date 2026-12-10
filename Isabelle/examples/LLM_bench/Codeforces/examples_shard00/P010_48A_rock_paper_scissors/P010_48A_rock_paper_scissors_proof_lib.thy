theory P010_48A_rock_paper_scissors_proof_lib imports P010_48A_rock_paper_scissors_goal begin

lemma row_read__beats:
  assumes "0 \<le> r" "r < 3" "Zlength mem = 3"
    "Zlength (Znth r mem []) = 16"
    "Znth 0 (Znth r mem []) None = Some v"
  shows "Array2_ExtLib.Array2.mixed_val (Znth r mem d) 0 = v"
    "Array2_ExtLib.Array2.replace_mixed_row r
      (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth r mem d) 0)) (Znth r mem d)) mem = mem"
proof -
  have row: "Znth r mem d = Znth r mem []"
  proof (rule Znth_indep)
    show "0 \<le> r" by (rule assms(1))
    show "r < Zlength mem" using assms(2,3) by linarith
  qed
  show val: "Array2_ExtLib.Array2.mixed_val (Znth r mem d) 0 = v"
    using assms(5) by (simp add: row Array2_ExtLib.Array2.mixed_val_def)
  have cell: "Some v = Znth 0 (Znth r mem d) None"
    using assms(5) row by simp
  show "Array2_ExtLib.Array2.replace_mixed_row r
      (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth r mem d) 0)) (Znth r mem d)) mem = mem"
    by (simp only: val cell Array2_ExtLib.Array2.replace_mixed_row_roundtrip)
qed

lemma player_gesture__beats:
  assumes "0 \<le> i" "i < 3"
    "Pre (Znth 0 players []) (Znth 1 players []) (Znth 2 players [])"
  shows "Gesture (Znth i players [])"
proof -
  have "i = 0 \<or> i = 1 \<or> i = 2" using assms(1,2) by linarith
  then show ?thesis using assms(3) by (auto simp: Pre_def)
qed

lemma head_wins__beats:
  assumes "Gesture a" "Gesture b"
    "(Znth 0 a 0 = 115 \<and> Znth 0 b 0 = 112) \<or>
     (Znth 0 a 0 = 114 \<and> Znth 0 b 0 = 115) \<or>
     (Znth 0 a 0 = 112 \<and> Znth 0 b 0 = 114)"
  shows "Beats a b"
proof -
  from assms(1) consider (ar) "a = rock" | (ap) "a = paper" | (as) "a = scissors"
    unfolding Gesture_def by blast
  then show ?thesis
  proof cases
    case ar
    from assms(2) consider (br) "b = rock" | (bp) "b = paper" | (bs) "b = scissors"
      unfolding Gesture_def by blast
    then show ?thesis
    proof cases
      case br
      show ?thesis using assms(3) ar br
        by (simp add: Beats_def rock_def paper_def scissors_def Znth_def)
    next
      case bp
      show ?thesis using assms(3) ar bp
        by (simp add: Beats_def rock_def paper_def scissors_def Znth_def)
    next
      case bs
      show ?thesis using assms(3) ar bs
        by (simp add: Beats_def rock_def paper_def scissors_def Znth_def)
    qed
  next
    case ap
    from assms(2) consider (br) "b = rock" | (bp) "b = paper" | (bs) "b = scissors"
      unfolding Gesture_def by blast
    then show ?thesis
    proof cases
      case br
      show ?thesis using assms(3) ap br
        by (simp add: Beats_def rock_def paper_def scissors_def Znth_def)
    next
      case bp
      show ?thesis using assms(3) ap bp
        by (simp add: Beats_def rock_def paper_def scissors_def Znth_def)
    next
      case bs
      show ?thesis using assms(3) ap bs
        by (simp add: Beats_def rock_def paper_def scissors_def Znth_def)
    qed
  next
    case as
    from assms(2) consider (br) "b = rock" | (bp) "b = paper" | (bs) "b = scissors"
      unfolding Gesture_def by blast
    then show ?thesis
    proof cases
      case br
      show ?thesis using assms(3) as br
        by (simp add: Beats_def rock_def paper_def scissors_def Znth_def)
    next
      case bp
      show ?thesis using assms(3) as bp
        by (simp add: Beats_def rock_def paper_def scissors_def Znth_def)
    next
      case bs
      show ?thesis using assms(3) as bs
        by (simp add: Beats_def rock_def paper_def scissors_def Znth_def)
    qed
  qed
qed

lemma row_bridge__beats:
  fixes gm :: "int option list list"
  assumes I: "0 \<le> i" "i < 3" and L: "Zlength gm = 3"
    and C: "Znth 0 (Znth i gm []) None = Some v"
  shows "Array2_ExtLib.Array2.mixed_val (Znth i gm d) 0 = v"
    and "Array2_ExtLib.Array2.replace_mixed_row i
      (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth i gm d) 0))
        (Znth i gm d)) gm = gm"
proof -
  have D: "Znth i gm d = Znth i gm []"
    using I L by (intro Znth_indep; simp)
  have V: "Znth 0 (Znth i gm d) None = Some v" using C D by simp
  show "Array2_ExtLib.Array2.mixed_val (Znth i gm d) 0 = v"
    by (simp add: Array2_ExtLib.Array2.mixed_val_def V)
  have S: "Some (Array2_ExtLib.Array2.mixed_val (Znth i gm d) 0) = Znth 0 (Znth i gm d) None"
    by (simp add: Array2_ExtLib.Array2.mixed_val_def V)
  show "Array2_ExtLib.Array2.replace_mixed_row i
      (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth i gm d) 0))
        (Znth i gm d)) gm = gm"
    by (simp only: S Array2_ExtLib.Array2.replace_mixed_row_roundtrip)
qed

lemma indexed_gesture__beats:
  assumes "Pre (Znth 0 ps []) (Znth 1 ps []) (Znth 2 ps [])"
    "0 \<le> i" "i < 3"
  shows "Gesture (Znth i ps [])"
proof -
  have "i = 0 \<or> i = 1 \<or> i = 2" using assms(2,3) by linarith
  then show ?thesis using assms(1) unfolding Pre_def by auto
qed

lemma beats_heads__beats:
  assumes "Gesture a" "Gesture b"
  shows "Beats a b \<longleftrightarrow>
    (Znth 0 a 0 = 114 \<and> Znth 0 b 0 = 115) \<or>
    (Znth 0 a 0 = 115 \<and> Znth 0 b 0 = 112) \<or>
    (Znth 0 a 0 = 112 \<and> Znth 0 b 0 = 114)"
  using assms unfolding Gesture_def
  by (elim disjE; hypsubst; simp add: Beats_def rock_def paper_def scissors_def Znth_def)

lemma gesture_heads__beats:
  assumes "Gesture a"
  shows "Znth 0 a 0 = 114 \<or> Znth 0 a 0 = 112 \<or> Znth 0 a 0 = 115"
  using assms unfolding Gesture_def
  by (elim disjE; hypsubst; simp add: rock_def paper_def scissors_def Znth_def)

lemma first_defined__beats:
  fixes rows :: "int option list list" and players :: "int list list"
  assumes lo: "0 \<le> i" and hi: "i < Zlength rows"
    and nonempty: "0 < Zlength (Znth i players [])"
    and cells: "\<forall>j. 0 \<le> j \<and> j < Zlength (Znth i players []) \<longrightarrow>
      Znth j (Znth i rows []) None = Some (Znth j (Znth i players []) 0)"
  shows "Array2_ExtLib.Array2.mixed_def (Znth i rows d) 0"
proof -
  have head: "Znth 0 (Znth i rows []) None = Some (Znth 0 (Znth i players []) 0)"
    using cells nonempty by auto
  have row: "Znth i rows d = Znth i rows []"
    by (rule Znth_indep[OF lo hi])
  show ?thesis using head unfolding row Array2_ExtLib.Array2.mixed_def_def by blast
qed

lemma cyclic_bounds__solver:
  fixes i :: int
  assumes "0 \<le> i" "i < 3"
  shows "0 \<le> zrem (i+1) 3 \<and> zrem (i+1) 3 < 3 \<and> i \<noteq> zrem (i+1) 3 \<and>
    0 \<le> zrem (i+2) 3 \<and> zrem (i+2) 3 < 3 \<and> i \<noteq> zrem (i+2) 3"
proof -
  have "i = 0 \<or> i = 1 \<or> i = 2" using assms by presburger
  then show ?thesis by (auto simp: zrem_def smod_int_alt_def)
qed

lemma gesture_positive__solver:
  assumes "Gesture g"
  shows "0 < Zlength g"
  using assms unfolding Gesture_def rock_def paper_def scissors_def by auto

lemma pre_positive__solver:
  assumes "Pre (Znth 0 players []) (Znth 1 players []) (Znth 2 players [])"
    "0 \<le> row" "row < 3"
  shows "0 < Zlength (Znth row players [])"
proof -
  have R: "row = 0 \<or> row = 1 \<or> row = 2" using assms by presburger
  have G: "Gesture (Znth 0 players [])" "Gesture (Znth 1 players [])" "Gesture (Znth 2 players [])"
    using assms(1) unfolding Pre_def by auto
  show ?thesis using R G gesture_positive__solver by blast
qed
end
