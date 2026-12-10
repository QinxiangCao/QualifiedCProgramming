theory P040_81A_plug_in_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition DeletePair :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "DeletePair a b \<longleftrightarrow> (\<exists>i. 0 \<le> i \<and> i < Zlength a - 1 \<and>
    Znth i a 0 = Znth (i + 1) a 0 \<and>
    b = sublist 0 i a @ sublist (i + 2) (Zlength a) a)"

definition ReducedFrom :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "ReducedFrom a b \<longleftrightarrow> (\<exists>st::int list list. st \<noteq> [] \<and>
    Znth 0 st [] = a \<and> Znth (Zlength st - 1) st [] = b \<and>
    (\<forall>i. 0 \<le> i \<and> i < Zlength st - 1 \<longrightarrow>
      DeletePair (Znth i st []) (Znth (i + 1) st [])) \<and>
    \<not> (\<exists>q. DeletePair b q))"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre s \<longleftrightarrow> True"

definition Spec :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "Spec s out \<longleftrightarrow> ReducedFrom s out"

lemma DeletePair_snoc__stack_transitions:
  fixes a b :: "int list" and c :: int
  assumes "DeletePair a b"
  shows "DeletePair (a @ [c]) (b @ [c])"
proof -
  obtain k where k: "0 \<le> k" "k < Zlength a - 1"
    "Znth k a 0 = Znth (k+1) a 0"
    "b = sublist 0 k a @ sublist (k+2) (Zlength a) a"
    using assms unfolding DeletePair_def by blast
  have reads: "Znth k (a@[c]) 0 = Znth (k+1) (a@[c]) 0"
    using k by (simp add: app_Znth1)
  have prefix: "sublist 0 k (a@[c]) = sublist 0 k a"
    by (rule sublist_split_app_l; use k in linarith)
  have suffix: "sublist (k+2) (Zlength (a@[c])) (a@[c]) =
      sublist (k+2) (Zlength a) a @ [c]"
    using k by (simp add: sublist_def take_append drop_append)
  show ?thesis unfolding DeletePair_def
    using k reads prefix suffix by (intro exI[where x=k]; auto)
qed

lemma no_DeletePair_snoc__stack_transitions:
  fixes st :: "int list" and c :: int
  assumes normal: "\<not> (\<exists>q. DeletePair st q)"
    and boundary: "st = [] \<or> Znth (Zlength st - 1) st 0 \<noteq> c"
  shows "\<not> (\<exists>q. DeletePair (st @ [c]) q)"
proof
  assume "\<exists>q. DeletePair (st @ [c]) q"
  then obtain k where k: "0 \<le> k" "k < Zlength st"
    "Znth k (st@[c]) 0 = Znth (k+1) (st@[c]) 0"
    unfolding DeletePair_def by auto
  show False
  proof (cases "k < Zlength st - 1")
    case True
    have "Znth k st 0 = Znth (k+1) st 0"
      using k True by (simp add: app_Znth1)
    then have "DeletePair st (sublist 0 k st @ sublist (k+2) (Zlength st) st)"
      using k True unfolding DeletePair_def by blast
    with normal show False by blast
  next
    case False
    have eq: "k = Zlength st - 1" using k False by linarith
    have lo: "0 \<le> Zlength st-1" and hi: "Zlength st-1 < Zlength st"
      using k eq by linarith+
    have left: "Znth (Zlength st-1) (st@[c]) 0 = Znth (Zlength st-1) st 0"
      by (rule app_Znth1[OF lo hi])
    have right: "Znth (Zlength st-1+1) (st@[c]) 0 = c"
      by (simp add: Znth_def nth_append)
    have "Znth (Zlength st - 1) st 0 = c"
      using k(3) eq left right by metis
    with boundary k show False by auto
  qed
qed

lemma no_DeletePair_prefix__stack_transitions:
  fixes st :: "int list"
  assumes normal: "\<not> (\<exists>q. DeletePair st q)"
  shows "\<not> (\<exists>q. DeletePair (sublist 0 (Zlength st - 1) st) q)"
proof
  assume "\<exists>q. DeletePair (sublist 0 (Zlength st - 1) st) q"
  then obtain k where k: "0 \<le> k"
    "k < Zlength (sublist 0 (Zlength st-1) st) - 1"
    "Znth k (sublist 0 (Zlength st-1) st) 0 = Znth (k+1) (sublist 0 (Zlength st-1) st) 0"
    unfolding DeletePair_def by blast
  have len: "Zlength (sublist 0 (Zlength st-1) st) \<le> Zlength st - 1"
    using k by (cases st; simp add: sublist_def)
  have "Znth k st 0 = Znth (k+1) st 0"
    using k len by (simp add: Znth_sublist0)
  then have "DeletePair st (sublist 0 k st @ sublist (k+2) (Zlength st) st)"
    using k len unfolding DeletePair_def by (intro exI[where x=k]; auto)
  with normal show False by blast
qed

lemma DeletePair_last_equal__stack_transitions:
  fixes st :: "int list" and c :: int
  assumes ne: "st \<noteq> []" and eq: "Znth (Zlength st-1) st 0 = c"
  shows "DeletePair (st@[c]) (sublist 0 (Zlength st-1) st)"
proof -
  have pos: "0 < Zlength st" using ne by (cases st; simp)
  have lo: "0 \<le> Zlength st-1" and hi: "Zlength st-1 < Zlength st"
    using pos by linarith+
  have left: "Znth (Zlength st-1) (st@[c]) 0 = Znth (Zlength st-1) st 0"
    by (rule app_Znth1[OF lo hi])
  have right: "Znth (Zlength st-1+1) (st@[c]) 0 = c"
    by (simp add: Znth_def nth_append)
  have reads: "Znth (Zlength st-1) (st@[c]) 0 = Znth (Zlength st-1+1) (st@[c]) 0"
    using eq left right by metis
  have prefix: "sublist 0 (Zlength st-1) (st@[c]) = sublist 0 (Zlength st-1) st"
    by (rule sublist_split_app_l; use pos in linarith)
  show ?thesis unfolding DeletePair_def
    by (intro exI[where x="Zlength st-1"]; use pos reads prefix in
      \<open>simp add: sublist_def\<close>)
qed

lemma Zlength_map__stack_transitions:
  fixes f :: "'a \<Rightarrow> 'b" and l :: "'a list"
  shows "Zlength (map f l) = Zlength l"
  by simp

lemma Znth_map__stack_transitions:
  fixes f :: "'a \<Rightarrow> 'b" and l :: "'a list" and d :: 'a and db :: 'b and i :: int
  assumes "0 \<le> i \<and> i < Zlength l"
  shows "Znth i (map f l) db = f (Znth i l d)"
proof -
  have bound: "nat i < length l" using assms by auto
  show ?thesis by (simp add: Znth_def bound)
qed

lemma Spec_extend_keep_distinct__stack_transitions:
  fixes xs st :: "int list" and c :: int
  assumes spec: "Spec xs st"
    and boundary: "st = [] \<or> Znth (Zlength st-1) st 0 \<noteq> c"
  shows "Spec (xs@[c]) (st@[c])"
proof -
  obtain states where states: "states \<noteq> []" "Znth 0 states [] = xs"
    "Znth (Zlength states-1) states [] = st"
    "\<forall>i. 0 \<le> i \<and> i < Zlength states-1 \<longrightarrow> DeletePair (Znth i states []) (Znth (i+1) states [])"
    "\<not> (\<exists>q. DeletePair st q)"
    using spec unfolding Spec_def ReducedFrom_def by blast
  have pos: "0 < Zlength states" using states(1) by (cases states; simp)
  have reads: "\<And>i. 0 \<le> i \<Longrightarrow> i < Zlength states \<Longrightarrow>
    Znth i (map (\<lambda>l. l@[c]) states) [] = Znth i states [] @ [c]"
    by (rule Znth_map__stack_transitions; simp)
  have steps: "\<forall>i. 0 \<le> i \<and> i < Zlength (map (\<lambda>l. l@[c]) states)-1 \<longrightarrow>
    DeletePair (Znth i (map (\<lambda>l. l@[c]) states) []) (Znth (i+1) (map (\<lambda>l. l@[c]) states) [])"
    using states(4) by (auto simp: reads intro: DeletePair_snoc__stack_transitions)
  show ?thesis unfolding Spec_def ReducedFrom_def
    apply (rule exI[where x="map (\<lambda>l. l@[c]) states"])
    using states pos steps reads no_DeletePair_snoc__stack_transitions[OF states(5) boundary]
    by auto
qed

lemma Spec_extend_drop_equal__stack_transitions:
  fixes xs st :: "int list" and c :: int
  assumes spec: "Spec xs st" and ne: "st \<noteq> []"
    and boundary: "Znth (Zlength st-1) st 0 = c"
  shows "Spec (xs@[c]) (sublist 0 (Zlength st-1) st)"
proof -
  obtain states where states: "states \<noteq> []" "Znth 0 states [] = xs"
    "Znth (Zlength states-1) states [] = st"
    "\<forall>i. 0 \<le> i \<and> i < Zlength states-1 \<longrightarrow> DeletePair (Znth i states []) (Znth (i+1) states [])"
    "\<not> (\<exists>q. DeletePair st q)"
    using spec unfolding Spec_def ReducedFrom_def by blast
  let ?lift = "map (\<lambda>l. l@[c]) states"
  let ?out = "sublist 0 (Zlength st-1) st"
  have pos: "0 < Zlength states" using states(1) by (cases states; simp)
  have reads: "\<And>i. 0 \<le> i \<Longrightarrow> i < Zlength states \<Longrightarrow>
    Znth i ?lift [] = Znth i states [] @ [c]"
    by (rule Znth_map__stack_transitions; simp)
  have steps: "\<forall>i. 0 \<le> i \<and> i < Zlength (?lift@[?out])-1 \<longrightarrow>
    DeletePair (Znth i (?lift@[?out]) []) (Znth (i+1) (?lift@[?out]) [])"
  proof (intro allI impI)
    fix i assume i: "0 \<le> i \<and> i < Zlength (?lift@[?out])-1"
    show "DeletePair (Znth i (?lift@[?out]) []) (Znth (i+1) (?lift@[?out]) [])"
    proof (cases "i < Zlength states-1")
      case True
      have bounds: "0 \<le> i" "i < Zlength ?lift" "0 \<le> i+1" "i+1 < Zlength ?lift"
        using i True by auto
      show ?thesis using states(4) i True
        by (simp add: app_Znth1[OF bounds(1,2)] app_Znth1[OF bounds(3,4)] reads
          DeletePair_snoc__stack_transitions)
    next
      case False
      have eq: "i = Zlength states-1" using i False by simp
      have lo: "0 \<le> Zlength states-1" and hi: "Zlength states-1 < Zlength states"
        using pos by linarith+
      have liftlast: "Znth (Zlength states-1) ?lift [] = st@[c]"
        using reads[OF lo hi] states(3) by simp
      have left: "Znth (Zlength states-1) (?lift@[?out]) [] = st@[c]"
      proof -
        have "Znth (Zlength states-1) (?lift@[?out]) [] = Znth (Zlength states-1) ?lift []"
          by (rule app_Znth1; use lo hi in simp)
        with liftlast show ?thesis by simp
      qed
      have right: "Znth (Zlength states-1+1) (?lift@[?out]) [] = ?out"
        by (simp add: Znth_def nth_append)
      show ?thesis unfolding eq
        by (simp only: left right; rule DeletePair_last_equal__stack_transitions[OF ne boundary])
    qed
  qed
  have first: "Znth 0 (?lift@[?out]) [] = xs@[c]"
  proof -
    have "Znth 0 (?lift@[?out]) [] = Znth 0 ?lift []"
      by (rule app_Znth1; use pos in simp)
    also have "... = Znth 0 states [] @ [c]"
      by (rule reads; use pos in simp)
    also have "... = xs@[c]" by (simp only: states(2))
    finally show ?thesis .
  qed
  have last: "Znth (Zlength (?lift@[?out])-1) (?lift@[?out]) [] = ?out"
    by (simp add: Znth_def nth_append)
  show ?thesis unfolding Spec_def ReducedFrom_def
    apply (rule exI[where x="?lift@[?out]"])
    using first last steps no_DeletePair_prefix__stack_transitions[OF states(5)]
    by auto
qed

end
